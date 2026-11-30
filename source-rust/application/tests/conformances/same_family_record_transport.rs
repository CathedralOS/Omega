//! Same-family record and requirement-bound selection transport across
//! proved-compatible indices (`wiki/spec/proofs/contracts.md#exact-matching-and-evidence-transport`).

use crate::program;

#[test]
fn indexed_data_record_transports_across_proved_indices_and_rejects_unproved() {
    let positive = r#"
data Bucket<const Limit: u64> [copy] {
    value: u64;
}

data Wrapper<const Limit: u64> [copy] {
    item: Bucket<Limit>;
}

data Bounded<const Limit: u64> [copy] requires value < Limit {
    value: u64;
}

machine take_doubled<const N: u64>(b: Bucket<2 * N>) -> u64
requires N < 1000
reaches none crashes none terminates {
    b.value
}

machine pass_algebraic<const N: u64>(b: Bucket<N + N>) -> u64
requires N < 1000
reaches none crashes none terminates {
    take_doubled::<N>(b)
}

machine pass_by_premise<const M: u64, const N: u64>(b: Bucket<M>) -> u64
requires N < 1000
requires M == N + N
reaches none crashes none terminates {
    take_doubled::<N>(b)
}

machine init_wrap_and_return<const M: u64, const N: u64>(b: Bucket<M>) -> Bucket<N>
requires M == N
reaches none crashes none terminates {
    let moved: Bucket<N> = b;
    let wrapped: Wrapper<N> = Wrapper { item: b };
    Bucket { value: moved.value +% wrapped.item.value }
}

machine read_bounded<const N: u64>(b: Bounded<N>) -> u64 reaches none crashes none terminates {
    b.value
}

machine forward_bounded<const M: u64, const N: u64>(b: Bounded<M>) -> u64
requires M == N
reaches none crashes none terminates {
    read_bounded::<N>(b)
}

machine bump<const N: u64>(b: @mutable Bucket<N>) reaches none crashes none terminates {
    b.value = b.value +% 1u64;
}

machine forward_bump<const M: u64, const N: u64>(b: @mutable Bucket<M>)
requires M == N
reaches none crashes none terminates {
    bump::<N>(b);
}

machine main() crashes Trap {
    let mutable b: Bucket<6> = Bucket { value: 5u64 };
    let a: u64 = pass_algebraic::<3>(b);
    let c: u64 = pass_by_premise::<6, 3>(b);
    let d: Bucket<6> = init_wrap_and_return::<6, 6>(b);
    let bounded: Bounded<6> = Bounded { value: 4u64 };
    let e: u64 = forward_bounded::<6, 6>(bounded);
    forward_bump::<6, 6>(@mutable b);
    transition a == 5u64 && c == 5u64 && d.value == 10u64 && e == 4u64 && b.value == 6u64 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: omitting `requires M == N` must be refused before
    // specialization even though the only call supplies equal indices `<6, 6>`.
    let unproved_value = r#"
data Bucket<const Limit: u64> [copy] {
    value: u64;
}

machine pass<const M: u64, const N: u64>(b: Bucket<M>) -> Bucket<N>
reaches none crashes none terminates {
    let moved: Bucket<N> = b;
    moved
}

machine main() {
    let b: Bucket<6> = Bucket { value: 5u64 };
    let _moved: Bucket<6> = pass::<6, 6>(b);
}
"#;
    let (output, combined) = program::invoke(unproved_value, &["--check"]);
    assert!(
        !output.status.success(),
        "unproved same-family value transport must be refused:\n{combined}"
    );
    assert!(
        combined.contains("cannot prove same-family record indices are equal"),
        "expected same-family index proof failure, got:\n{combined}"
    );

    // Negative twin 2: mutable borrow handback without index premise is refused.
    let unproved_mutable = r#"
data Bucket<const Limit: u64> [copy] {
    value: u64;
}

machine bump<const N: u64>(b: @mutable Bucket<N>) reaches none crashes none terminates {
    b.value = b.value +% 1u64;
}

machine forward_bump<const M: u64, const N: u64>(b: @mutable Bucket<M>)
reaches none crashes none terminates {
    bump::<N>(b);
}

machine main() {
    let mutable b: Bucket<6> = Bucket { value: 5u64 };
    forward_bump::<6, 6>(@mutable b);
}
"#;
    let (output, combined) = program::invoke(unproved_mutable, &["--check"]);
    assert!(
        !output.status.success(),
        "unproved mutable borrow transport must be refused:\n{combined}"
    );
    assert!(
        combined.contains("cannot prove same-family record indices are equal"),
        "expected same-family index proof failure for mutable borrow, got:\n{combined}"
    );

    // Negative twin 3: distinct originating declarations never transport even
    // when their indices are proved equal and their fields have the same layout.
    let different_declaration = r#"
data BucketA<const Limit: u64> [copy] {
    value: u64;
}

data BucketB<const Limit: u64> [copy] {
    value: u64;
}

machine pass<const M: u64, const N: u64>(b: BucketA<M>) -> BucketB<N>
requires M == N
reaches none crashes none terminates {
    let moved: BucketB<N> = b;
    moved
}

machine main() {
    let b: BucketA<6> = BucketA { value: 5u64 };
    let _moved: BucketB<6> = pass::<6, 6>(b);
}
"#;
    let (output, combined) = program::invoke(different_declaration, &["--check"]);
    assert!(
        !output.status.success(),
        "distinct originating data declarations must not transport:\n{combined}"
    );
}

#[test]
fn static_and_runtime_operation_records_transport_across_proved_indices_and_reject_unproved() {
    let positive = r#"
trait Ops<const N: u64> {
    machine read() -> u32 reaches none crashes none terminates;
}

OpsSix satisfies Ops<6> {
    machine read() -> u32 reaches none crashes none terminates { 7u32 }
}

machine run_ops<const N: u64, const O: Ops<N>>() -> u32 reaches none crashes none terminates {
    O::read()
}

machine forward_ops<const M: u64, const N: u64, const O: Ops<M>>() -> u32
requires M == N
reaches none crashes none terminates {
    run_ops::<N, O>()
}

machine reindex_ops<const M: u64, const N: u64>(ops: Ops<M>) -> Ops<N>
requires M == N
reaches none crashes none terminates {
    ops
}

machine invoke_six(ops: @Ops<6>) -> u32 reaches none crashes none terminates {
    ops.read()
}

machine main() crashes Trap {
    let from_static: u32 = forward_ops::<6, 6, OpsSix>();
    let runtime_ops: Ops<6> = Ops { read: OpsSix::read };
    let moved_ops: Ops<6> = reindex_ops::<6, 6>(runtime_ops);
    let from_runtime: u32 = invoke_six(@moved_ops);
    transition from_static == 7u32 && from_runtime == 7u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: static operation record forwarding without `requires M == N`.
    let unproved_static = r#"
trait Ops<const N: u64> {
    machine read() -> u32 reaches none crashes none terminates;
}

OpsSix satisfies Ops<6> {
    machine read() -> u32 reaches none crashes none terminates { 7u32 }
}

machine run_ops<const N: u64, const O: Ops<N>>() -> u32 reaches none crashes none terminates {
    O::read()
}

machine forward_ops<const M: u64, const N: u64, const O: Ops<M>>() -> u32
reaches none crashes none terminates {
    run_ops::<N, O>()
}

machine main() {
    let _v: u32 = forward_ops::<6, 6, OpsSix>();
}
"#;
    let (output, combined) = program::invoke(unproved_static, &["--check"]);
    assert!(
        !output.status.success(),
        "unproved static operation-record forwarding must be refused:\n{combined}"
    );
    assert!(
        combined.contains("cannot prove same-family record indices are equal"),
        "expected same-family index proof failure, got:\n{combined}"
    );

    // Negative twin 2: runtime operation record transport without `requires M == N`.
    let unproved_runtime = r#"
trait Ops<const N: u64> {
    machine read() -> u32 reaches none crashes none terminates;
}

OpsSix satisfies Ops<6> {
    machine read() -> u32 reaches none crashes none terminates { 7u32 }
}

machine reindex_ops<const M: u64, const N: u64>(ops: Ops<M>) -> Ops<N>
reaches none crashes none terminates {
    ops
}

machine main() {
    let runtime_ops: Ops<6> = Ops { read: OpsSix::read };
    let _moved: Ops<6> = reindex_ops::<6, 6>(runtime_ops);
}
"#;
    let (output, combined) = program::invoke(unproved_runtime, &["--check"]);
    assert!(
        !output.status.success(),
        "unproved runtime operation-record transport must be refused:\n{combined}"
    );
    assert!(
        combined.contains("cannot prove same-family record indices are equal"),
        "expected same-family index proof failure, got:\n{combined}"
    );

    // Negative twin 3: distinct originating trait declarations never transport.
    let different_trait = r#"
trait OpsA<const N: u64> {
    machine read() -> u32 reaches none crashes none terminates;
}

trait OpsB<const N: u64> {
    machine read() -> u32 reaches none crashes none terminates;
}

OpsSix satisfies OpsA<6> {
    machine read() -> u32 reaches none crashes none terminates { 7u32 }
}

machine run_ops<const N: u64, const O: OpsB<N>>() -> u32 reaches none crashes none terminates {
    O::read()
}

machine forward_ops<const M: u64, const N: u64, const O: OpsA<M>>() -> u32
requires M == N
reaches none crashes none terminates {
    run_ops::<N, O>()
}

machine main() {
    let _v: u32 = forward_ops::<6, 6, OpsSix>();
}
"#;
    let (output, combined) = program::invoke(different_trait, &["--check"]);
    assert!(
        !output.status.success(),
        "different trait declarations must not transport:\n{combined}"
    );
    assert!(
        combined.contains("another declared schema"),
        "expected schema mismatch refusal, got:\n{combined}"
    );
}

#[test]
fn requirement_bound_selection_crosses_proved_equal_application_and_rejects_mismatch() {
    let positive = r#"
trait G<const N: u64> {
    machine go() -> u32 reaches none crashes none terminates;
}

Owner satisfies G<2 + 2> {
    machine go() -> u32 reaches none crashes none terminates { 42u32 }
}

Selected satisfies G<4> {
    G::go = Owner::go;
}

machine main() crashes Trap {
    let r: u32 = Selected::go();
    transition r == 42u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: unequal closed indices are refused.
    let unequal_indices = r#"
trait G<const N: u64> {
    machine go() -> u32 reaches none crashes none terminates;
}

Owner satisfies G<2 + 3> {
    machine go() -> u32 reaches none crashes none terminates { 42u32 }
}

Selected satisfies G<4> {
    G::go = Owner::go;
}

machine main() {
    let _r: u32 = Selected::go();
}
"#;
    let (output, combined) = program::invoke(unequal_indices, &["--check"]);
    assert!(
        !output.status.success(),
        "selection across unequal trait indices must be refused:\n{combined}"
    );

    // Negative twin 2: a requirement-bound selection from another trait
    // declaration cannot satisfy `G::go`.
    let other_requirement = r#"
trait G<const N: u64> {
    machine go() -> u32 reaches none crashes none terminates;
}

trait Other<const N: u64> {
    machine go() -> u32 reaches none crashes none terminates;
}

Owner satisfies Other<4> {
    machine go() -> u32 reaches none crashes none terminates { 42u32 }
}

Selected satisfies G<4> {
    G::go = Owner::go;
}

machine main() {
    let _r: u32 = Selected::go();
}
"#;
    let (output, combined) = program::invoke(other_requirement, &["--check"]);
    assert!(
        !output.status.success(),
        "selection from a different requirement declaration must be refused:\n{combined}"
    );
}
