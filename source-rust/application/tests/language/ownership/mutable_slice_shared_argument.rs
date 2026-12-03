//! A mutable byte view lent to a shared-view parameter compiles natively.
//!
//! `fill(view: @mutable [u8])` calls `at(@view, 3)` where `at` takes `@[u8]`.
//! The source compiler copies the view's descriptor and lends the copy, so
//! native instruction selection must accept a shared borrow of that copied
//! descriptor; it used to refuse it with "borrowed call argument does not
//! match its retained source geometry and ABI".

use super::{program, support};

#[test]
fn a_mutable_byte_view_lends_to_a_shared_view_parameter_when_interpreted_and_built() {
    program::assert_fixture_silent_return(
        &support::repository_root()
            .join("source-rust/application/tests/fixtures/views/run/mutable_slice_shared_argument"),
    );
}

#[test]
fn a_stored_mutable_byte_slice_writes_to_the_original_array() {
    program::assert_silent_return(
        r"machine replace(cells: @mutable [u8; 4]) {
    let mutable window: @mutable [u8] = @mutable cells[1u64..3u64];
    window[1u64] = 91u8;
}
machine main() crashes? Trap {
    let mutable cells: [u8; 4] = [13u8, 37u8, 23u8, 19u8];
    replace(@mutable cells);
    match cells[0u64] == 13u8 && cells[1u64] == 37u8
        && cells[2u64] == 91u8 && cells[3u64] == 19u8 {
        true -> {}, false -> { crash Trap; },
    }
}
",
    );
}
