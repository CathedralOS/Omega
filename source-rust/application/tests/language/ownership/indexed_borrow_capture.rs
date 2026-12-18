// Tests that indexed borrows retain their element address across block edges,
// reject shared-to-mutable upgrades, and preserve bounds checks on computed stores.

use super::{program, support};

fn fixture(tier: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/generics")
        .join(tier)
        .join("indexed_borrow_capture")
}

#[test]
fn indexed_borrows_keep_their_original_bytes_when_interpreted_and_built() {
    program::assert_fixture_silent_return(&fixture("run"));
}

#[test]
fn a_shared_indexed_borrow_cannot_become_mutable() {
    let (output, report) = program::check_fixture(&fixture("fail"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("the caller lends only immutable access to this argument and its parameter writes through it"),
        "{report}"
    );
}

#[test]
fn a_computed_store_in_a_match_arm_keeps_its_checked_selector() {
    const SOURCE: &str = "public machine overwrite(view: @mutable [u32], i: u64) -> u32 {
        match i +% 1u64 < view.length {
            true -> match view[i +% 1u64] == 0u32 {
                true -> { view[i +% 1u64] = 47u32; 47u32 }, false -> 0u32,
            }, false -> 0u32,
        }
    }
    machine main() crashes? Trap {
        mutable row: [u32; 3] = [0u32,0u32,0u32];
        let changed: u32 = overwrite(@mutable row[..], 0u64);
        match changed == 47u32 && row[1u64] == 47u32 {
            true -> {}, false -> { crash Trap; },
        }
    }";
    program::assert_silent_return(SOURCE);
    let (output, report) = program::invoke(
        &SOURCE.replace("view[i +% 1u64] = ", "view[i +% 2u64] = "),
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("bound") || report.contains("extent"),
        "{report}"
    );
}
