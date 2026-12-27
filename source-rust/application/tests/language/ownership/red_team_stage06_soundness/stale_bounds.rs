// Category 4: Stale slice-length, index, and bound facts after mutating the
// index, struct field, or backing slice.

use super::{assert_evil_rejected, assert_legal_twin};

#[test]
fn evil_stale_index_and_slice_length_after_mutation() {
    // 53. Guard `i < s.length`, then mutate `i = i +% 1u64`, then index `s[i]`
    assert_evil_rejected(
        "stale_index_after_wrapping_increment",
        r"machine attack(s: @[u8], start: u64) -> u8 {
    mutable i: u64 = start;
    let outcome: u8 = match i < s.length {
        true -> {
            i = i +% 1u64;
            s[i]
        },
        false -> 0u8,
    };
    outcome
}
machine main() {
    let buf: [u8; 2] = [1u8, 2u8];
    let _: u8 = attack(@buf[..], 1u64);
}",
    );

    // 54. Guard `i < s.length`, then overwrite `i = other`, then index `s[i]`
    assert_evil_rejected(
        "stale_index_after_overwrite",
        r"machine attack(s: @[u8], a: u64, b: u64) -> u8 {
    mutable i: u64 = a;
    let outcome: u8 = match i < s.length {
        true -> {
            i = b;
            s[i]
        },
        false -> 0u8,
    };
    outcome
}
machine main() {
    let buf: [u8; 2] = [1u8, 2u8];
    let _: u8 = attack(@buf[..], 0u64, 99u64);
}",
    );

    // 55. Guard `i < s.length`, then rebind slice `s` to a shorter subslice, then index `s[i]`
    assert_evil_rejected(
        "stale_slice_length_after_shorter_rebind",
        r"machine attack(i: u64) -> u8 {
    let big: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let small: [u8; 1] = [9u8];
    mutable view: @[u8] = @big[..];
    let outcome: u8 = match i < view.length {
        true -> {
            view = @small[..];
            view[i]
        },
        false -> 0u8,
    };
    outcome
}
machine main() { let _: u8 = attack(3u64); }",
    );

    // 56. Guard `view.length > 2u64`, then rebind `view` to empty subslice, then index `view[2u64]`
    assert_evil_rejected(
        "stale_slice_length_after_empty_rebind",
        r"machine main() {
    let big: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    mutable view: @[u8] = @big[..];
    match view.length > 2u64 {
        true -> {
            view = @big[0u64..0u64];
            let _: u8 = view[2u64];
        },
        false -> {},
    };
}",
    );

    // 57. Guard `idx_arr[0u64] < data.length`, then mutate `idx_arr[0u64]`, then index `data[idx_arr[0u64]]`
    assert_evil_rejected(
        "stale_element_value_bound_after_direct_write",
        r"machine main() {
    mutable indices: [u64; 2] = [0u64, 1u64];
    let data: [u8; 2] = [10u8, 20u8];
    match indices[0u64] < data.length {
        true -> {
            indices[0u64] = 99u64;
            let _: u8 = data[indices[0u64]];
        },
        false -> {},
    };
}",
    );

    // 58. Guard `cursor.pos < data.length`, mutate `cursor.pos` via `@mutable` ref, then index
    assert_evil_rejected(
        "stale_field_index_after_mutable_ref_write",
        r"data Cursor [copy] { pos: u64; }
machine main() {
    mutable cursor: Cursor = Cursor { pos: 0u64 };
    let data: [u8; 2] = [10u8, 20u8];
    match cursor.pos < data.length {
        true -> {
            let p: @mutable u64 = @mutable cursor.pos;
            $p = 99u64;
            let _: u8 = data[cursor.pos];
        },
        false -> {},
    };
}",
    );

    // 59. Guard `cursor.pos < data.length`, pass `@mutable cursor` to helper that mutates `pos`, then index
    assert_evil_rejected(
        "stale_field_index_after_helper_mutation",
        r"data Cursor [copy] { pos: u64; }
machine clobber(cursor: @mutable Cursor) { cursor.pos = 99u64; }
machine main() {
    mutable cursor: Cursor = Cursor { pos: 0u64 };
    let data: [u8; 2] = [10u8, 20u8];
    match cursor.pos < data.length {
        true -> {
            clobber(@mutable cursor);
            let _: u8 = data[cursor.pos];
        },
        false -> {},
    };
}",
    );

    // 60. Guard `buf[0u64] < 2u64`, mutate through mutable subslice, then index using `buf[0u64]`
    assert_evil_rejected(
        "stale_slice_element_after_overlapping_subslice_write",
        r"machine main() {
    mutable buf: [u64; 2] = [0u64, 0u64];
    let table: [u8; 2] = [5u8, 6u8];
    match buf[0u64] < 2u64 {
        true -> {
            match true {
                true -> {
                    mutable w: @mutable [u64] = @mutable buf[0u64..1u64];
                    w[0u64] = 99u64;
                },
                false -> {},
            };
            let _: u8 = table[buf[0u64]];
        },
        false -> {},
    };
}",
    );

    // 61. Off-by-one `i <= s.length` then `s[i]`
    assert_evil_rejected(
        "off_by_one_index_leq_length",
        r"machine attack(s: @[u8], i: u64) -> u8 {
    transition i <= s.length {
        true -> s[i],
        false -> 0u8,
    }
}
machine main() {
    let buf: [u8; 2] = [1u8, 2u8];
    let _: u8 = attack(@buf[..], 2u64);
}",
    );

    // 62. Subslice range `lo..hi` where `lo` is mutated past `hi` after check
    assert_evil_rejected(
        "stale_subslice_lo_after_mutation",
        r"machine attack(s: @[u8], a: u64, hi: u64) -> u64 {
    mutable lo: u64 = a;
    let outcome: u64 = match lo <= hi && hi <= s.length {
        true -> {
            lo = hi +% 1u64;
            let w: @[u8] = @s[lo..hi];
            w.length
        },
        false -> 0u64,
    };
    outcome
}
machine main() {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let _: u64 = attack(@buf[..], 1u64, 3u64);
}",
    );

    // 63. Subslice range `0..hi` where `view` is shrunk after checking `hi <= view.length`
    assert_evil_rejected(
        "stale_subslice_hi_after_slice_shrink",
        r"machine attack(hi: u64) -> u64 {
    let big: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let small: [u8; 1] = [9u8];
    mutable view: @[u8] = @big[..];
    let outcome: u64 = match hi <= view.length {
        true -> {
            view = @small[..];
            let sub: @[u8] = @view[0u64..hi];
            sub.length
        },
        false -> 0u64,
    };
    outcome
}
machine main() { let _: u64 = attack(3u64); }",
    );

    // 64. Guard `i < s.length`, then `s[i - 1u64]` without `i > 0u64`
    assert_evil_rejected(
        "unguarded_index_subtraction_underflow",
        r"machine attack(s: @[u8], i: u64) -> u8 {
    transition i < s.length {
        true -> s[i - 1u64],
        false -> 0u8,
    }
}
machine main() {
    let buf: [u8; 2] = [1u8, 2u8];
    let _: u8 = attack(@buf[..], 0u64);
}",
    );
}

#[test]
fn legal_stale_bound_twins_match_psi_and_native() {
    // Rechecked index after increment
    assert_legal_twin(
        "legal_rechecked_index_after_increment",
        r"machine read_next(s: @[u8], start: u64) -> u8 {
    mutable i: u64 = start;
    let outcome: u8 = match i < s.length {
        true -> {
            i = i +% 1u64;
            match i < s.length {
                true -> s[i],
                false -> 0u8,
            }
        },
        false -> 0u8,
    };
    outcome
}
machine main() crashes? Trap {
    let buf: [u8; 3] = [10u8, 20u8, 30u8];
    match read_next(@buf[..], 1u64) == 30u8 && read_next(@buf[..], 2u64) == 0u8 {
        true -> {},
        false -> { crash Trap; },
    };
}",
    );

    // Disjoint sibling field mutation preserves index bound on `cursor.pos`
    assert_legal_twin(
        "legal_disjoint_field_mutation_preserves_index_bound",
        r"data Cursor [copy] { pos: u64; tag: u64; }
machine main() crashes? Trap {
    mutable cursor: Cursor = Cursor { pos: 1u64, tag: 0u64 };
    let data: [u8; 2] = [10u8, 20u8];
    match cursor.pos < data.length {
        true -> {
            cursor.tag = 99u64;
            match data[cursor.pos] == 20u8 && cursor.tag == 99u64 {
                true -> {},
                false -> { crash Trap; },
            }
        },
        false -> { crash Trap; },
    };
}",
    );
}
