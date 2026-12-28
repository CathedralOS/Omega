// Category 4: Stale slice-length, index, and bound facts after mutating the
// index, struct field, or backing slice.

use super::{assert_all_evil_rejected, assert_all_legal_twins};

#[test]
fn evil_stale_index_and_slice_length_after_mutation() {
    assert_all_evil_rejected(&[
        (
            "stale_index_after_wrapping_increment",
            "machine attack(s: @[u8], start: u64) -> u8 {\n    mutable i: u64 = start;\n    let outcome: u8 = match i < s.length { true -> { i = i +% 1u64; s[i] }, false -> 0u8, };\n    outcome\n}\nmachine main() { let buf: [u8; 2] = [1u8, 2u8]; let _: u8 = attack(@buf[..], 1u64); }",
        ),
        (
            "stale_index_after_overwrite",
            "machine attack(s: @[u8], a: u64, b: u64) -> u8 {\n    mutable i: u64 = a;\n    let outcome: u8 = match i < s.length { true -> { i = b; s[i] }, false -> 0u8, };\n    outcome\n}\nmachine main() { let buf: [u8; 2] = [1u8, 2u8]; let _: u8 = attack(@buf[..], 0u64, 99u64); }",
        ),
        (
            "stale_slice_length_after_shorter_rebind",
            "machine attack(i: u64) -> u8 {\n    let big: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let small: [u8; 1] = [9u8];\n    mutable view: @[u8] = @big[..];\n    let outcome: u8 = match i < view.length { true -> { view = @small[..]; view[i] }, false -> 0u8, };\n    outcome\n}\nmachine main() { let _: u8 = attack(3u64); }",
        ),
        (
            "stale_slice_length_after_empty_rebind",
            "machine main() {\n    let big: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; mutable view: @[u8] = @big[..];\n    match view.length > 2u64 { true -> { view = @big[0u64..0u64]; let _: u8 = view[2u64]; }, false -> {}, };\n}",
        ),
        (
            "stale_element_value_bound_after_direct_write",
            "machine main() {\n    mutable indices: [u64; 2] = [0u64, 1u64]; let data: [u8; 2] = [10u8, 20u8];\n    match indices[0u64] < data.length { true -> { indices[0u64] = 99u64; let _: u8 = data[indices[0u64]]; }, false -> {}, };\n}",
        ),
        (
            "stale_field_index_after_mutable_ref_write",
            "data Cursor [copy] { pos: u64; }\nmachine main() {\n    mutable cursor: Cursor = Cursor { pos: 0u64 }; let data: [u8; 2] = [10u8, 20u8];\n    match cursor.pos < data.length { true -> { let p: @mutable u64 = @mutable cursor.pos; $p = 99u64; let _: u8 = data[cursor.pos]; }, false -> {}, };\n}",
        ),
        (
            "stale_field_index_after_helper_mutation",
            "data Cursor [copy] { pos: u64; }\nmachine clobber(cursor: @mutable Cursor) { cursor.pos = 99u64; }\nmachine main() {\n    mutable cursor: Cursor = Cursor { pos: 0u64 }; let data: [u8; 2] = [10u8, 20u8];\n    match cursor.pos < data.length { true -> { clobber(@mutable cursor); let _: u8 = data[cursor.pos]; }, false -> {}, };\n}",
        ),
        (
            "stale_slice_element_after_overlapping_subslice_write",
            "machine main() {\n    mutable buf: [u64; 2] = [0u64, 0u64]; let table: [u8; 2] = [5u8, 6u8];\n    match buf[0u64] < 2u64 {\n        true -> { match true { true -> { mutable w: @mutable [u64] = @mutable buf[0u64..1u64]; w[0u64] = 99u64; }, false -> {}, }; let _: u8 = table[buf[0u64]]; },\n        false -> {},\n    };\n}",
        ),
        (
            "off_by_one_index_leq_length",
            "machine attack(s: @[u8], i: u64) -> u8 { transition i <= s.length { true -> s[i], false -> 0u8, } }\nmachine main() { let buf: [u8; 2] = [1u8, 2u8]; let _: u8 = attack(@buf[..], 2u64); }",
        ),
        (
            "stale_subslice_lo_after_mutation",
            "machine attack(s: @[u8], a: u64, hi: u64) -> u64 {\n    mutable lo: u64 = a;\n    let outcome: u64 = match lo <= hi && hi <= s.length { true -> { lo = hi +% 1u64; let w: @[u8] = @s[lo..hi]; w.length }, false -> 0u64, };\n    outcome\n}\nmachine main() { let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let _: u64 = attack(@buf[..], 1u64, 3u64); }",
        ),
        (
            "stale_subslice_hi_after_slice_shrink",
            "machine attack(hi: u64) -> u64 {\n    let big: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let small: [u8; 1] = [9u8]; mutable view: @[u8] = @big[..];\n    let outcome: u64 = match hi <= view.length { true -> { view = @small[..]; let sub: @[u8] = @view[0u64..hi]; sub.length }, false -> 0u64, };\n    outcome\n}\nmachine main() { let _: u64 = attack(3u64); }",
        ),
        (
            "unguarded_index_subtraction_underflow",
            "machine attack(s: @[u8], i: u64) -> u8 { transition i < s.length { true -> s[i - 1u64], false -> 0u8, } }\nmachine main() { let buf: [u8; 2] = [1u8, 2u8]; let _: u8 = attack(@buf[..], 0u64); }",
        ),
    ]);
}

#[test]
fn legal_stale_bound_twins_match_psi_and_native() {
    assert_all_legal_twins(&[
        (
            "legal_rechecked_index_after_increment",
            "machine read_next(s: @[u8], start: u64) -> u8 {\n    mutable i: u64 = start;\n    let outcome: u8 = match i < s.length { true -> { i = i +% 1u64; match i < s.length { true -> s[i], false -> 0u8, } }, false -> 0u8, };\n    outcome\n}\nmachine main() crashes? Trap {\n    let buf: [u8; 3] = [10u8, 20u8, 30u8];\n    match read_next(@buf[..], 1u64) == 30u8 && read_next(@buf[..], 2u64) == 0u8 { true -> {}, false -> { crash Trap; }, };\n}",
        ),
        (
            "legal_disjoint_field_mutation_preserves_index_bound",
            "data Cursor [copy] { pos: u64; tag: u64; }\nmachine main() crashes? Trap {\n    mutable cursor: Cursor = Cursor { pos: 1u64, tag: 0u64 }; let data: [u8; 2] = [10u8, 20u8];\n    match cursor.pos < data.length { true -> { cursor.tag = 99u64; match data[cursor.pos] == 20u8 && cursor.tag == 99u64 { true -> {}, false -> { crash Trap; }, } }, false -> { crash Trap; }, };\n}",
        ),
    ]);
}
