// We stress-test deep generic monomorphization (5-level nesting, const-generic arithmetic,
// generic traits and conformances with const parameters, `size_of`/`align_of` on generic
// instantiations, and diamond generic instantiations), verifying Native == Psi agreement,
// `--every-validator` cleanliness, and sound fail-closed rejection on negative twins.

#[path = "../../support/program.rs"]
mod program;

fn assert_native_psi_and_validators(source: &str) {
    program::assert_silent_return(source);

    let (output, report) = program::invoke(source, &["build", "--every-validator"]);
    assert!(
        output.status.success(),
        "expected `--every-validator` build to succeed:\n{report}"
    );
}

fn assert_rejected_cleanly(source: &str, label: &str) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "{label}: expected clean exit-1 rejection, got {:?}:\n{report}",
        output.status
    );
    let lower = report.to_ascii_lowercase();
    assert!(
        !lower.contains("panicked at")
            && !lower.contains("internal compiler error")
            && !lower.contains("thread '"),
        "{label}: unexpected panic/ICE in diagnostic:\n{report}"
    );
}

#[test]
fn nested_generics_five_levels_deep_agree_between_native_and_psi() {
    let source = r#"
data Slot<U, const M: u64> {
    tag: u64;
    item: U;
}

data Boxed<U, const M: u64> {
    slot: Slot<U, M>;
    extra: u64;
}

data ArrayHolder<T, const N: u64> {
    values: [T; N];
}

data Pair<A, B> {
    first: A;
    second: B;
}

data Wrapper<Inner> {
    inner: Inner;
    stamp: u64;
}

machine sum_u32<const N: u64>(items: @[u32; N]) -> u32
requires N > 0u64 && N <= 8u64 {
    let slice: @[u32] = items as @[u32];
    loop_sum(slice, 0u64, 0u32)

    machine loop_sum(arr: @[u32], index: u64, acc: u32) -> u32
    requires index <= arr.length
    terminates by arr.length - index {
        transition index < arr.length {
            true -> loop_sum(arr, index + 1u64, acc +% arr[index]),
            false -> acc,
        }
    }
}

machine extract_score<const N: u64, const M: u64>(
    wrapped: Wrapper<Pair<ArrayHolder<u32, N>, Boxed<u64, M>>>
) -> u64
requires N > 0u64 && N <= 8u64 {
    let array_sum: u64 = sum_u32::<N>(@wrapped.inner.first.values) as u64;
    let boxed_val: u64 = wrapped.inner.second.slot.item +% wrapped.inner.second.slot.tag;
    array_sum +% boxed_val +% wrapped.inner.second.extra +% wrapped.stamp +% M
}

machine make_wrapped<T, U, const N: u64, const M: u64>(
    values: [T; N],
    item: U,
    tag: u64,
    extra: u64,
    stamp: u64
) -> Wrapper<Pair<ArrayHolder<T, N>, Boxed<U, M>>> {
    Wrapper::<Pair<ArrayHolder<T, N>, Boxed<U, M>>> {
        inner: Pair::<ArrayHolder<T, N>, Boxed<U, M>> {
            first: ArrayHolder::<T, N> { values: values },
            second: Boxed::<U, M> {
                slot: Slot::<U, M> { tag: tag, item: item },
                extra: extra,
            },
        },
        stamp: stamp,
    }
}

machine main() crashes? Trap {
    let w1: Wrapper<Pair<ArrayHolder<u32, 3u64>, Boxed<u64, 2u64>>> =
        make_wrapped::<u32, u64, 3u64, 2u64>([10u32, 20u32, 30u32], 7u64, 1u64, 5u64, 9u64);
    let s1: u64 = extract_score::<3u64, 2u64>(w1);

    let w2: Wrapper<Pair<ArrayHolder<u32, 4u64>, Boxed<u64, 5u64>>> =
        make_wrapped::<u32, u64, 4u64, 5u64>([1u32, 2u32, 3u32, 4u32], 100u64, 11u64, 3u64, 6u64);
    let s2: u64 = extract_score::<4u64, 5u64>(w2);

    // s1 = (10+20+30) + (7+1) + 5 + 9 + 2 = 84
    // s2 = (1+2+3+4) + (100+11) + 3 + 6 + 5 = 135
    transition s1 == 84u64 && s2 == 135u64 {
        true -> done(),
        false -> bad(),
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_native_psi_and_validators(source);

    // Negative twin 1: mismatched inner const parameter (4u64 vs 3u64).
    let wrong_const = source.replace(
        "extract_score::<3u64, 2u64>(w1)",
        "extract_score::<4u64, 2u64>(w1)",
    );
    assert_rejected_cleanly(&wrong_const, "nested_generics_wrong_const");

    // Negative twin 2: mismatched nested type parameter (u16 vs u64 in Boxed).
    let wrong_type = source.replace(
        "make_wrapped::<u32, u64, 3u64, 2u64>([10u32, 20u32, 30u32], 7u64, 1u64, 5u64, 9u64)",
        "make_wrapped::<u32, u16, 3u64, 2u64>([10u32, 20u32, 30u32], 7u16, 1u64, 5u64, 9u64)",
    );
    assert_rejected_cleanly(&wrong_type, "nested_generics_wrong_type");
}

#[test]
fn const_generic_arithmetic_n_plus_1_times_2_minus_1() {
    let source = r#"
data SizedBuf<T, const N: u64> {
    items: [T; N];
}

data PlusOne<T, const N: u64> = SizedBuf<T, N + 1u64>;
data Doubled<T, const N: u64> = SizedBuf<T, N * 2u64>;
data MinusOne<T, const N: u64> = SizedBuf<T, N - 1u64>;

machine push_tail<const N: u64>(buf: SizedBuf<u32, N>, extra: u32) -> PlusOne<u32, N>
requires N >= 1u64 && N <= 8u64 {
    mutable out: [u32; N + 1u64];
    copy_loop(@buf.items as @[u32], @mutable out as @mutable [u32], extra, 0u64);
    SizedBuf::<u32, N + 1u64> { items: out }

    machine copy_loop(src: @[u32], dst: @mutable [u32], tail_val: u32, index: u64)
    requires src.length <= 8u64 && dst.length == src.length + 1u64 && index <= src.length
    terminates by src.length - index {
        transition index < src.length {
            true -> copy_loop_advance(src, dst, tail_val, index),
            false -> copy_loop_finish(src, dst, tail_val, index),
        }

        machine copy_loop_advance(src: @[u32], dst: @mutable [u32], tail_val: u32, index: u64)
    requires src.length <= 8u64 && dst.length == src.length + 1u64 && index <= src.length
    terminates by src.length - index
            requires index < src.length {
                dst[index] = src[index];
                copy_loop(src, dst, tail_val, index + 1u64)
            }

        machine copy_loop_finish(src: @[u32], dst: @mutable [u32], tail_val: u32, index: u64)
    requires src.length <= 8u64 && dst.length == src.length + 1u64 && index <= src.length
    terminates by src.length - index
            requires index >= src.length {
                dst[src.length] = tail_val;
            }
    }
}

machine double_buf<const N: u64>(buf: SizedBuf<u32, N>) -> Doubled<u32, N>
requires N >= 1u64 && N <= 8u64 {
    mutable out: [u32; N * 2u64];
    dup_loop(@buf.items as @[u32], @mutable out as @mutable [u32], 0u64);
    SizedBuf::<u32, N * 2u64> { items: out }

    machine dup_loop(src: @[u32], dst: @mutable [u32], index: u64)
    requires src.length <= 8u64 && dst.length == src.length + src.length && index <= src.length
    terminates by src.length - index {
        transition index < src.length {
            true -> dup_loop_advance(src, dst, index),
            false -> {},
        }

        machine dup_loop_advance(src: @[u32], dst: @mutable [u32], index: u64)
    requires src.length <= 8u64 && dst.length == src.length + src.length && index <= src.length
    terminates by src.length - index
            requires index < src.length {
                dst[index] = src[index];
                let mirror: u64 = index + src.length;
                transition mirror < dst.length {
                    true -> dup_loop_step_2(src, dst, index, mirror),
                    false -> {},
                }

                machine dup_loop_step_2(src: @[u32], dst: @mutable [u32], index: u64, mirror: u64)
    requires src.length <= 8u64 && dst.length == src.length + src.length && index <= src.length
    terminates by src.length - index
            requires index < src.length
                    requires mirror < dst.length {
                        dst[mirror] = src[index] *% 2u32;
                        dup_loop(src, dst, index + 1u64)
                    }
            }
    }
}

machine drop_last<const N: u64>(buf: SizedBuf<u32, N>) -> MinusOne<u32, N>
requires N >= 2u64 && N <= 8u64 {
    mutable out: [u32; N - 1u64];
    trim_loop(@buf.items as @[u32], @mutable out as @mutable [u32], 0u64);
    SizedBuf::<u32, N - 1u64> { items: out }

    machine trim_loop(src: @[u32], dst: @mutable [u32], index: u64)
    requires src.length >= 2u64 && dst.length == src.length - 1u64 && index <= dst.length
    terminates by dst.length - index {
        transition index < dst.length {
            true -> trim_loop_advance(src, dst, index),
            false -> {},
        }

        machine trim_loop_advance(src: @[u32], dst: @mutable [u32], index: u64)
    requires src.length >= 2u64 && dst.length == src.length - 1u64 && index <= dst.length
    terminates by dst.length - index
            requires index < dst.length {
                dst[index] = src[index];
                trim_loop(src, dst, index + 1u64)
            }
    }
}

machine main() crashes? Trap {
    let base: SizedBuf<u32, 3u64> = SizedBuf::<u32, 3u64> { items: [2u32, 5u32, 9u32] };
    let grown: SizedBuf<u32, 4u64> = push_tail::<3u64>(base, 13u32);
    let doubled: SizedBuf<u32, 6u64> = double_buf::<3u64>(SizedBuf::<u32, 3u64> { items: [2u32, 5u32, 9u32] });
    let trimmed: SizedBuf<u32, 3u64> = drop_last::<4u64>(grown);

    let ok_grown: bool8 = trimmed.items[0] == 2u32 && trimmed.items[1] == 5u32 && trimmed.items[2] == 9u32;
    let ok_doubled: bool8 = doubled.items[0] == 2u32
        && doubled.items[2] == 9u32
        && doubled.items[3] == 4u32
        && doubled.items[4] == 10u32
        && doubled.items[5] == 18u32;

    transition ok_grown && ok_doubled {
        true -> done(),
        false -> bad(),
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_native_psi_and_validators(source);

    // Negative twin 1: wrong resulting const-arithmetic length (5u64 instead of 4u64).
    let wrong_length = source.replace(
        "let grown: SizedBuf<u32, 4u64> = push_tail::<3u64>(base, 13u32);",
        "let grown: SizedBuf<u32, 5u64> = push_tail::<3u64>(base, 13u32);",
    );
    assert_rejected_cleanly(&wrong_length, "const_arith_wrong_len");

    // Negative twin 2: underflow precondition violation on N - 1 (calling drop_last::<1u64>).
    let underflow_call = source.replace(
        "let trimmed: SizedBuf<u32, 3u64> = drop_last::<4u64>(grown);",
        "let one: SizedBuf<u32, 1u64> = SizedBuf::<u32, 1u64> { items: [7u32] }; let trimmed: SizedBuf<u32, 0u64> = drop_last::<1u64>(one);",
    );
    assert_rejected_cleanly(&underflow_call, "const_arith_underflow_precondition");
}

#[test]
fn generic_traits_conformances_and_const_parameters() {
    let source = r#"
trait Reducer<T, const Scale: u64> {
    machine combine(acc: T, item: T) -> T reaches none;
    machine bias() -> u64 reaches none;
}

SumScaled2 satisfies Reducer<u32, 2u64> {
    machine combine(acc: u32, item: u32) -> u32 reaches none {
        acc +% (item *% 2u32)
    }
    machine bias() -> u64 reaches none { 2u64 }
}

SumScaled5 satisfies Reducer<u64, 5u64> {
    machine combine(acc: u64, item: u64) -> u64 reaches none {
        acc +% (item *% 5u64)
    }
    machine bias() -> u64 reaches none { 5u64 }
}

machine fold_array<T, const N: u64, const Scale: u64, const R: Reducer<T, Scale>>(
    items: @[T; N],
    init: T
) -> T
requires N > 0u64 && N <= 8u64 {
    step(items as @[T], 0u64, init)

    machine step(arr: @[T], index: u64, acc: T) -> T
    requires index <= arr.length
    terminates by arr.length - index {
        transition index < arr.length {
            true -> step_advance(arr, index, acc),
            false -> acc,
        }

        machine step_advance(arr: @[T], index: u64, acc: T) -> T
    requires index <= arr.length
    terminates by arr.length - index
            requires index < arr.length { step(arr, index + 1u64, R::combine(acc, arr[index])) }
    }
}

machine read_bias<T, const Scale: u64, const R: Reducer<T, Scale>>() -> u64 {
    R::bias() +% Scale
}

machine main() crashes? Trap {
    let arr32: [u32; 3] = [1u32, 3u32, 5u32];
    let r32: u32 = fold_array::<u32, 3u64, 2u64, SumScaled2>(@arr32, 10u32);
    let b2: u64 = read_bias::<u32, 2u64, SumScaled2>();

    let arr64: [u64; 4] = [2u64, 4u64, 6u64, 8u64];
    let r64: u64 = fold_array::<u64, 4u64, 5u64, SumScaled5>(@arr64, 1u64);
    let b5: u64 = read_bias::<u64, 5u64, SumScaled5>();

    // r32 = 10 + 2*(1+3+5) = 28, b2 = 4
    // r64 = 1 + 5*(2+4+6+8) = 101, b5 = 10
    transition r32 == 28u32 && b2 == 4u64 && r64 == 101u64 && b5 == 10u64 {
        true -> done(),
        false -> bad(),
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_native_psi_and_validators(source);

    // Negative twin: supplying conformance with mismatched const Scale (SumScaled5 for Scale=2).
    let wrong_conformance = source.replace(
        "read_bias::<u32, 2u64, SumScaled2>()",
        "read_bias::<u32, 2u64, SumScaled5>()",
    );
    assert_rejected_cleanly(&wrong_conformance, "generic_trait_wrong_conformance");
}

#[test]
fn size_of_and_align_of_on_generic_instantiations() {
    let source = r#"
data Pair<A, B> {
    first: A;
    second: B;
}

data Buffer<T, const N: u64> {
    elements: [T; N];
    count: u64;
}

machine check_array_size<T, const N: u64>() -> bool8
requires N > 0u64 && N <= 16u64 {
    size_of::<[T; N]>() == size_of::<T>() *% N
        && align_of::<[T; N]>() == align_of::<T>()
}

machine measure_buffer<T, const N: u64>() -> u64
requires N > 0u64 && N <= 16u64 {
    size_of::<Buffer<T, N>>() +% align_of::<Buffer<T, N>>()
}

machine check_plus_one_layout<T, const N: u64>() -> bool8
requires N > 0u64 && N <= 16u64 {
    size_of::<[T; N + 1u64]>() == size_of::<[T; N]>() +% size_of::<T>()
}

machine main() crashes? Trap {
    let ok_u8: bool8 = check_array_size::<u8, 7u64>() && check_plus_one_layout::<u8, 7u64>();
    let ok_u16: bool8 = check_array_size::<u16, 5u64>() && check_plus_one_layout::<u16, 5u64>();
    let ok_u32: bool8 = check_array_size::<u32, 4u64>() && check_plus_one_layout::<u32, 4u64>();
    let ok_u64: bool8 = check_array_size::<u64, 3u64>() && check_plus_one_layout::<u64, 3u64>();
    let ok_pair: bool8 = check_array_size::<Pair<u8, u64>, 3u64>()
        && align_of::<Pair<u8, u64>>() == 8u64
        && size_of::<Pair<u8, u64>>() == 16u64;

    let buf_metric_u32: u64 = measure_buffer::<u32, 4u64>();
    let buf_metric_u8: u64 = measure_buffer::<u8, 8u64>();
    // Buffer<u32, 4>: [u32; 4] (16) + u64 (8) = 24, align 8 -> 32
    // Buffer<u8, 8>: [u8; 8] (8) + u64 (8) = 16, align 8 -> 24
    transition ok_u8 && ok_u16 && ok_u32 && ok_u64 && ok_pair
        && buf_metric_u32 == 32u64
        && buf_metric_u8 == 24u64 {
        true -> done(),
        false -> bad(),
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_native_psi_and_validators(source);

    // Negative twin: violating requires contract on generic size_of machine.
    let bad_req = source.replace(
        "check_array_size::<u8, 7u64>()",
        "check_array_size::<u8, 0u64>()",
    );
    assert_rejected_cleanly(&bad_req, "size_of_generic_precondition_violation");
}

#[test]
fn diamond_generic_instantiations_share_canonical_identity() {
    let source = r#"
data Base<T, const N: u64> {
    items: [T; N];
    tag: u64;
}

data Left<T, const N: u64> {
    inner: Base<T, N>;
}

data Right<T, const N: u64> {
    inner: Base<T, N>;
}

data Diamond<T, const N: u64> {
    left: Left<T, N>;
    right: Right<T, N>;
}

data AliasPlus<T, const N: u64> = Base<T, N + 1u64>;
data AliasSame<T, const N: u64> = Base<T, 1u64 + N>;

machine combine_bases<const N: u64>(a: Base<u32, N>, b: Base<u32, N>) -> u64
requires N > 0u64 && N <= 8u64 {
    (a.items[0] as u64) +% (b.items[N - 1u64] as u64) +% a.tag +% b.tag
}

machine unify_diamond<const N: u64>(d: Diamond<u32, N>) -> u64
requires N > 0u64 && N <= 8u64 {
    combine_bases::<N>(d.left.inner, d.right.inner)
}

machine main() crashes? Trap {
    let d: Diamond<u32, 3u64> = Diamond::<u32, 3u64> {
        left: Left::<u32, 3u64> {
            inner: Base::<u32, 3u64> { items: [10u32, 20u32, 30u32], tag: 1u64 },
        },
        right: Right::<u32, 3u64> {
            inner: Base::<u32, 3u64> { items: [40u32, 50u32, 60u32], tag: 2u64 },
        },
    };
    let s1: u64 = unify_diamond::<3u64>(d);

    let a: AliasPlus<u32, 2u64> = Base::<u32, 3u64> { items: [5u32, 6u32, 7u32], tag: 3u64 };
    let b: AliasSame<u32, 2u64> = Base::<u32, 3u64> { items: [8u32, 9u32, 10u32], tag: 4u64 };
    let s2: u64 = combine_bases::<3u64>(a, b);

    // s1 = 10 + 60 + 1 + 2 = 73
    // s2 = 5 + 10 + 3 + 4 = 22
    transition s1 == 73u64 && s2 == 22u64 {
        true -> done(),
        false -> bad(),
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_native_psi_and_validators(source);

    // Negative twin: mismatched diamond const arguments.
    let mismatched = source.replace(
        "combine_bases::<N>(d.left.inner, d.right.inner)",
        "let other: Base<u32, N + 1u64> = Base::<u32, N + 1u64> { items: [0u32; N + 1u64], tag: 0u64 }; combine_bases::<N>(d.left.inner, other)",
    );
    assert_rejected_cleanly(&mismatched, "diamond_mismatched_const");
}
