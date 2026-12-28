// Verifies same-family data record, operation record, and requirement-bound
// selection transport across proved-compatible indices (`wiki/spec/proofs/contracts.md`).

use crate::program;

const SAME_FAMILY_INDEX_DIAGNOSTIC: &str = "cannot prove same-family record indices are equal";

fn assert_check_refused(source: &str, expected_fragment: Option<&str>, context: &str) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{context}:\n{report}");
    if let Some(fragment) = expected_fragment {
        assert!(
            report.contains(fragment),
            "{context}: expected `{fragment}`, got:\n{report}"
        );
    }
}

#[test]
fn indexed_data_record_transports_across_proved_indices_and_rejects_unproved() {
    let bucket_declaration = "data Bucket<const Limit: u64> [copy] { value: u64; }\n";
    let positive_source = format!(
        "{bucket_declaration}\
         data Wrapper<const Limit: u64> [copy] {{ item: Bucket<Limit>; }}\n\
         data Bounded<const Limit: u64> [copy] requires value < Limit {{ value: u64; }}\n\
         machine take_doubled<const N: u64>(b: Bucket<2 * N>) -> u64 requires N < 1000 reaches none {{ b.value }}\n\
         machine pass_algebraic<const N: u64>(b: Bucket<N + N>) -> u64 requires N < 1000 reaches none {{ take_doubled::<N>(b) }}\n\
         machine pass_by_premise<const M: u64, const N: u64>(b: Bucket<M>) -> u64 requires N < 1000 requires M == N + N reaches none {{ take_doubled::<N>(b) }}\n\
         machine init_wrap_and_return<const M: u64, const N: u64>(b: Bucket<M>) -> Bucket<N> requires M == N reaches none {{\n\
             let moved: Bucket<N> = b;\n\
             let wrapped: Wrapper<N> = Wrapper {{ item: b }};\n\
             Bucket {{ value: moved.value +% wrapped.item.value }}\n\
         }}\n\
         machine read_bounded<const N: u64>(b: Bounded<N>) -> u64 reaches none {{ b.value }}\n\
         machine forward_bounded<const M: u64, const N: u64>(b: Bounded<M>) -> u64 requires M == N reaches none {{ read_bounded::<N>(b) }}\n\
         machine bump<const N: u64>(b: @mutable Bucket<N>) reaches none {{ b.value = b.value +% 1u64; }}\n\
         machine forward_bump<const M: u64, const N: u64>(b: @mutable Bucket<M>) requires M == N reaches none {{ bump::<N>(b); }}\n\
         machine main() crashes? Trap {{\n\
             mutable bucket: Bucket<6> = Bucket {{ value: 5u64 }};\n\
             let algebraic: u64 = pass_algebraic::<3>(bucket);\n\
             let by_premise: u64 = pass_by_premise::<6, 3>(bucket);\n\
             let returned: Bucket<6> = init_wrap_and_return::<6, 6>(bucket);\n\
             let bounded: Bounded<6> = Bounded {{ value: 4u64 }};\n\
             let forwarded: u64 = forward_bounded::<6, 6>(bounded);\n\
             forward_bump::<6, 6>(@mutable bucket);\n\
             transition algebraic == 5u64 && by_premise == 5u64 && returned.value == 10u64 && forwarded == 4u64 && bucket.value == 6u64 {{\n\
                 true -> done(), false -> wrong()\n\
             }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    );
    program::assert_silent_return(&positive_source);

    // Negative twin 1: omitting `requires M == N` must be refused before specialization.
    assert_check_refused(
        &format!(
            "{bucket_declaration}\
             machine pass<const M: u64, const N: u64>(b: Bucket<M>) -> Bucket<N> reaches none {{ let moved: Bucket<N> = b; moved }}\n\
             machine main() {{ let b: Bucket<6> = Bucket {{ value: 5u64 }}; let _moved: Bucket<6> = pass::<6, 6>(b); }}\n"
        ),
        Some(SAME_FAMILY_INDEX_DIAGNOSTIC),
        "unproved same-family value transport must be refused",
    );

    // Negative twin 2: mutable borrow handback without index premise is refused.
    assert_check_refused(
        &format!(
            "{bucket_declaration}\
             machine bump<const N: u64>(b: @mutable Bucket<N>) reaches none {{ b.value = b.value +% 1u64; }}\n\
             machine forward_bump<const M: u64, const N: u64>(b: @mutable Bucket<M>) reaches none {{ bump::<N>(b); }}\n\
             machine main() {{ mutable b: Bucket<6> = Bucket {{ value: 5u64 }}; forward_bump::<6, 6>(@mutable b); }}\n"
        ),
        Some(SAME_FAMILY_INDEX_DIAGNOSTIC),
        "unproved mutable borrow transport must be refused",
    );

    // Negative twin 3: distinct originating declarations never transport.
    assert_check_refused(
        "data BucketA<const Limit: u64> [copy] { value: u64; }\n\
         data BucketB<const Limit: u64> [copy] { value: u64; }\n\
         machine pass<const M: u64, const N: u64>(b: BucketA<M>) -> BucketB<N> requires M == N reaches none { let moved: BucketB<N> = b; moved }\n\
         machine main() { let b: BucketA<6> = BucketA { value: 5u64 }; let _moved: BucketB<6> = pass::<6, 6>(b); }\n",
        None,
        "distinct originating data declarations must not transport",
    );
}

#[test]
fn static_and_runtime_operation_records_transport_across_proved_indices_and_reject_unproved() {
    let ops_prelude = "trait Ops<const N: u64> { machine read() -> u32 reaches none; }\n\
                       OpsSix satisfies Ops<6> { machine read() -> u32 reaches none { 7u32 } }\n";
    let positive_source = format!(
        "{ops_prelude}\
         machine run_ops<const N: u64, const O: Ops<N>>() -> u32 reaches none {{ O::read() }}\n\
         machine forward_ops<const M: u64, const N: u64, const O: Ops<M>>() -> u32 requires M == N reaches none {{ run_ops::<N, O>() }}\n\
         machine reindex_ops<const M: u64, const N: u64>(ops: Ops<M>) -> Ops<N> requires M == N reaches none {{ ops }}\n\
         machine invoke_six(ops: @Ops<6>) -> u32 reaches none {{ invoke ops.read() }}\n\
         machine main() crashes? Trap {{\n\
             let from_static: u32 = forward_ops::<6, 6, OpsSix>();\n\
             let runtime_ops: Ops<6> = Ops {{ read: OpsSix::read }};\n\
             let moved_ops: Ops<6> = reindex_ops::<6, 6>(runtime_ops);\n\
             let from_runtime: u32 = invoke_six(@moved_ops);\n\
             transition from_static == 7u32 && from_runtime == 7u32 {{ true -> done(), false -> wrong() }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    );
    program::assert_silent_return(&positive_source);

    // Negative twin 1: static operation record forwarding without `requires M == N`.
    assert_check_refused(
        &format!(
            "{ops_prelude}\
             machine run_ops<const N: u64, const O: Ops<N>>() -> u32 reaches none {{ O::read() }}\n\
             machine forward_ops<const M: u64, const N: u64, const O: Ops<M>>() -> u32 reaches none {{ run_ops::<N, O>() }}\n\
             machine main() {{ let _v: u32 = forward_ops::<6, 6, OpsSix>(); }}\n"
        ),
        Some(SAME_FAMILY_INDEX_DIAGNOSTIC),
        "unproved static operation-record forwarding must be refused",
    );

    // Negative twin 2: runtime operation record transport without `requires M == N`.
    assert_check_refused(
        &format!(
            "{ops_prelude}\
             machine reindex_ops<const M: u64, const N: u64>(ops: Ops<M>) -> Ops<N> reaches none {{ ops }}\n\
             machine main() {{ let runtime_ops: Ops<6> = Ops {{ read: OpsSix::read }}; let _moved: Ops<6> = reindex_ops::<6, 6>(runtime_ops); }}\n"
        ),
        Some(SAME_FAMILY_INDEX_DIAGNOSTIC),
        "unproved runtime operation-record transport must be refused",
    );

    // Negative twin 3: distinct originating trait declarations never transport.
    assert_check_refused(
        "trait OpsA<const N: u64> { machine read() -> u32 reaches none; }\n\
         trait OpsB<const N: u64> { machine read() -> u32 reaches none; }\n\
         OpsSix satisfies OpsA<6> { machine read() -> u32 reaches none { 7u32 } }\n\
         machine run_ops<const N: u64, const O: OpsB<N>>() -> u32 reaches none { O::read() }\n\
         machine forward_ops<const M: u64, const N: u64, const O: OpsA<M>>() -> u32 requires M == N reaches none { run_ops::<N, O>() }\n\
         machine main() { let _v: u32 = forward_ops::<6, 6, OpsSix>(); }\n",
        Some("another declared schema"),
        "different trait declarations must not transport",
    );
}

#[test]
fn requirement_bound_selection_crosses_proved_equal_application_and_rejects_mismatch() {
    let positive_source = r#"
trait G<const N: u64> { machine go() -> u32 reaches none; }
Owner satisfies G<2 + 2> { machine go() -> u32 reaches none { 42u32 } }
Selected satisfies G<4> { G::go = Owner::go; }
machine main() crashes? Trap {
    let r: u32 = Selected::go();
    transition r == 42u32 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive_source);

    // Negative twin 1: unequal closed indices are refused.
    assert_check_refused(
        &positive_source.replace("G<2 + 2>", "G<2 + 3>"),
        None,
        "selection across unequal trait indices must be refused",
    );

    // Negative twin 2: a requirement-bound selection from another trait declaration cannot satisfy `G::go`.
    assert_check_refused(
        "trait G<const N: u64> { machine go() -> u32 reaches none; }\n\
         trait Other<const N: u64> { machine go() -> u32 reaches none; }\n\
         Owner satisfies Other<4> { machine go() -> u32 reaches none { 42u32 } }\n\
         Selected satisfies G<4> { G::go = Owner::go; }\n\
         machine main() { let _r: u32 = Selected::go(); }\n",
        None,
        "selection from a different requirement declaration must be refused",
    );
}
