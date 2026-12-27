// Category 3: Dangling tail borrows of local storage returned from helpers or
// stored into outer views.

use super::{assert_evil_rejected, assert_legal_twin};

#[test]
fn evil_dangling_returned_local_borrows() {
    // 41. Return shared ref to local scalar
    assert_evil_rejected(
        "return_shared_ref_to_local_scalar",
        r"machine leak<'a>() -> @'a i64 {
    let local: i64 = 42;
    @local
}
machine main() { let _: @i64 = leak(); }",
    );

    // 42. Return `@mutable` ref to local scalar
    assert_evil_rejected(
        "return_mutable_ref_to_local_scalar",
        r"machine leak<'a>() -> @'a mutable i64 {
    mutable local: i64 = 42;
    @mutable local
}
machine main() { let _: @mutable i64 = leak(); }",
    );

    // 43. Return shared slice of local array
    assert_evil_rejected(
        "return_shared_slice_of_local_array",
        r"machine leak<'a>() -> @'a [u8] {
    let local: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    @local[..]
}
machine main() { let _: @[u8] = leak(); }",
    );

    // 44. Return `@mutable` subslice of local array
    assert_evil_rejected(
        "return_mutable_subslice_of_local_array",
        r"machine leak<'a>() -> @'a mutable [u8] {
    mutable local: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    @mutable local[1u64..3u64]
}
machine main() { let _: @mutable [u8] = leak(); }",
    );

    // 45. Return view struct borrowing local storage
    assert_evil_rejected(
        "return_view_struct_borrowing_local",
        r"data View<'a> { ptr: @'a i64; }
machine leak<'a>() -> View<'a> {
    let local: i64 = 7;
    View { ptr: @local }
}
machine main() { let _: View = leak(); }",
    );

    // 46. Return sum variant borrowing local array
    assert_evil_rejected(
        "return_sum_variant_borrowing_local",
        r"data Found<'a> { case Missing; case Bytes(data: @'a [u8]); }
machine leak<'a>() -> Found<'a> {
    let local: [u8; 3] = [1u8, 2u8, 3u8];
    Found::Bytes { data: @local[..] }
}
machine main() { let _: Found = leak(); }",
    );

    // 47. Return ref selected in `transition` mixing param ref and local ref
    assert_evil_rejected(
        "return_transition_mixing_param_and_local_ref",
        r"machine leak<'a>(input: @'a i64, flag: bool8) -> @'a i64 {
    let local: i64 = 99;
    transition flag {
        true -> input,
        false -> @local
    }
}
machine main() {
    let x: i64 = 1;
    let _: @i64 = leak(@x, false);
}",
    );

    // 48. Return ref to temporary record literal
    assert_evil_rejected(
        "return_ref_to_temporary_record",
        r"data Box [copy] { v: i64; }
machine leak<'a>() -> @'a Box {
    @Box { v: 13 }
}
machine main() { let _: @Box = leak(); }",
    );

    // 49. Return ref to by-value parameter (owned parameter dies on return)
    assert_evil_rejected(
        "return_ref_to_by_value_parameter",
        r"machine leak<'a>(owned: i64) -> @'a i64 {
    @owned
}
machine main() { let _: @i64 = leak(5); }",
    );
}

#[test]
fn evil_dangling_outer_view_storage() {
    // 50. Store borrow of affine record field into outer `mutable` ref, then consume the record
    assert_evil_rejected(
        "store_moved_affine_field_ref_into_outer_mutable_ref",
        r"data Token { id: i64; }
machine consume(token: Token) -> i64 { token.id }
machine main() crashes? Trap {
    let fallback: i64 = 1;
    mutable slot: @i64 = @fallback;
    let inner: Token = Token { id: 99 };
    slot = @inner.id;
    let _: i64 = consume(inner);
    transition $slot == 99 { true -> {}, false -> { crash Trap; }, }
}",
    );

    // 51. Store subslice of affine record's array into outer `mutable` view, then consume the record
    assert_evil_rejected(
        "store_moved_affine_array_slice_into_outer_mutable_view",
        r"data Packet { bytes: [u8; 3]; }
machine consume(packet: Packet) -> u8 { packet.bytes[0u64] }
machine main() crashes? Trap {
    let fallback: [u8; 2] = [1u8, 2u8];
    mutable window: @[u8] = @fallback[..];
    let inner: Packet = Packet { bytes: [7u8, 8u8, 9u8] };
    window = @inner.bytes[1u64..3u64];
    let _: u8 = consume(inner);
    transition window[0u64] == 8u8 { true -> {}, false -> { crash Trap; }, }
}",
    );

    // 52. Helper writes borrow of its own local into caller's `@mutable` view out-parameter
    assert_evil_rejected(
        "write_local_ref_into_out_param_view",
        r"machine stash<'a>(out: @mutable @'a i64) {
    let local: i64 = 123;
    $out = @local;
}
machine main() crashes? Trap {
    let base: i64 = 1;
    mutable slot: @i64 = @base;
    stash(@mutable slot);
    transition $slot == 123 { true -> {}, false -> { crash Trap; }, }
}",
    );
}

#[test]
fn legal_borrowed_return_twins_match_psi_and_native() {
    // Return ref to borrowed parameter
    assert_legal_twin(
        "legal_return_ref_to_borrowed_parameter",
        r"data Pair [copy] { left: i64; right: i64; }
machine project<'a>(pair: @'a Pair) -> @'a i64 { @pair.right }
machine main() crashes? Trap {
    let pair: Pair = Pair { left: 10, right: 42 };
    let r: @i64 = project(@pair);
    transition $r == 42 { true -> {}, false -> { crash Trap; }, }
}",
    );

    // Return subslice of borrowed parameter
    assert_legal_twin(
        "legal_return_subslice_of_borrowed_parameter",
        r"machine slice_tail<'a>(buf: @'a [u8]) -> @'a [u8]
requires buf.length >= 2u64
{
    @buf[1u64..]
}
machine main() crashes? Trap {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let tail: @[u8] = slice_tail(@buf[..]);
    transition tail.length == 3u64 && tail[0u64] == 2u8 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Return view struct borrowing parameter
    assert_legal_twin(
        "legal_return_view_struct_borrowing_parameter",
        r"data View<'a> { ptr: @'a i64; }
machine wrap<'a>(input: @'a i64) -> View<'a> { View { ptr: input } }
machine main() crashes? Trap {
    let value: i64 = 77;
    let view: View = wrap(@value);
    transition $view.ptr == 77 { true -> {}, false -> { crash Trap; }, }
}",
    );
}
