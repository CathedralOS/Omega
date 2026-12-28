// Category 3: Dangling tail borrows of local storage returned from helpers or
// stored into outer views.

use super::{assert_all_evil_rejected, assert_all_legal_twins};

#[test]
fn evil_dangling_returned_local_borrows() {
    assert_all_evil_rejected(&[
        (
            "return_shared_ref_to_local_scalar",
            "machine leak<'a>() -> @'a i64 { let local: i64 = 42; @local }\nmachine main() { let _: @i64 = leak(); }",
        ),
        (
            "return_mutable_ref_to_local_scalar",
            "machine leak<'a>() -> @'a mutable i64 { mutable local: i64 = 42; @mutable local }\nmachine main() { let _: @mutable i64 = leak(); }",
        ),
        (
            "return_shared_slice_of_local_array",
            "machine leak<'a>() -> @'a [u8] { let local: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; @local[..] }\nmachine main() { let _: @[u8] = leak(); }",
        ),
        (
            "return_mutable_subslice_of_local_array",
            "machine leak<'a>() -> @'a mutable [u8] { mutable local: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; @mutable local[1u64..3u64] }\nmachine main() { let _: @mutable [u8] = leak(); }",
        ),
        (
            "return_view_struct_borrowing_local",
            "data View<'a> { ptr: @'a i64; }\nmachine leak<'a>() -> View<'a> { let local: i64 = 7; View { ptr: @local } }\nmachine main() { let _: View = leak(); }",
        ),
        (
            "return_sum_variant_borrowing_local",
            "data Found<'a> { case Missing; case Bytes(data: @'a [u8]); }\nmachine leak<'a>() -> Found<'a> { let local: [u8; 3] = [1u8, 2u8, 3u8]; Found::Bytes { data: @local[..] } }\nmachine main() { let _: Found = leak(); }",
        ),
        (
            "return_transition_mixing_param_and_local_ref",
            "machine leak<'a>(input: @'a i64, flag: bool8) -> @'a i64 { let local: i64 = 99; transition flag { true -> input, false -> @local } }\nmachine main() { let x: i64 = 1; let _: @i64 = leak(@x, false); }",
        ),
        (
            "return_ref_to_temporary_record",
            "data Box [copy] { v: i64; }\nmachine leak<'a>() -> @'a Box { @Box { v: 13 } }\nmachine main() { let _: @Box = leak(); }",
        ),
        (
            "return_ref_to_by_value_parameter",
            "machine leak<'a>(owned: i64) -> @'a i64 { @owned }\nmachine main() { let _: @i64 = leak(5); }",
        ),
    ]);
}

#[test]
fn evil_dangling_outer_view_storage() {
    assert_all_evil_rejected(&[
        (
            "store_moved_affine_field_ref_into_outer_mutable_ref",
            "data Token { id: i64; }\nmachine consume(token: Token) -> i64 { token.id }\nmachine main() crashes? Trap {\n    let fallback: i64 = 1; mutable slot: @i64 = @fallback;\n    let inner: Token = Token { id: 99 }; slot = @inner.id;\n    let _: i64 = consume(inner);\n    transition $slot == 99 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
        (
            "store_moved_affine_array_slice_into_outer_mutable_view",
            "data Packet { bytes: [u8; 3]; }\nmachine consume(packet: Packet) -> u8 { packet.bytes[0u64] }\nmachine main() crashes? Trap {\n    let fallback: [u8; 2] = [1u8, 2u8]; mutable window: @[u8] = @fallback[..];\n    let inner: Packet = Packet { bytes: [7u8, 8u8, 9u8] }; window = @inner.bytes[1u64..3u64];\n    let _: u8 = consume(inner);\n    transition window[0u64] == 8u8 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
        (
            "write_local_ref_into_out_param_view",
            "machine stash<'a>(out: @mutable @'a i64) { let local: i64 = 123; $out = @local; }\nmachine main() crashes? Trap {\n    let base: i64 = 1; mutable slot: @i64 = @base;\n    stash(@mutable slot);\n    transition $slot == 123 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
    ]);
}

#[test]
fn legal_borrowed_return_twins_match_psi_and_native() {
    assert_all_legal_twins(&[
        (
            "legal_return_ref_to_borrowed_parameter",
            "data Pair [copy] { left: i64; right: i64; }\nmachine project<'a>(pair: @'a Pair) -> @'a i64 { @pair.right }\nmachine main() crashes? Trap { let pair: Pair = Pair { left: 10, right: 42 }; let r: @i64 = project(@pair); transition $r == 42 { true -> {}, false -> { crash Trap; }, } }",
        ),
        (
            "legal_return_subslice_of_borrowed_parameter",
            "machine slice_tail<'a>(buf: @'a [u8]) -> @'a [u8] requires buf.length >= 2u64 { @buf[1u64..] }\nmachine main() crashes? Trap { let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let tail: @[u8] = slice_tail(@buf[..]); transition tail.length == 3u64 && tail[0u64] == 2u8 { true -> {}, false -> { crash Trap; }, } }",
        ),
        (
            "legal_return_view_struct_borrowing_parameter",
            "data View<'a> { ptr: @'a i64; }\nmachine wrap<'a>(input: @'a i64) -> View<'a> { View { ptr: input } }\nmachine main() crashes? Trap { let value: i64 = 77; let view: View = wrap(@value); transition $view.ptr == 77 { true -> {}, false -> { crash Trap; }, } }",
        ),
    ]);
}
