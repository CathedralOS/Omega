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
        let outcome: u32 = match i +% 1u64 < view.length {
            true -> match view[i +% 1u64] == 0u32 {
                true -> { view[i +% 1u64] = 47u32; 47u32 }, false -> 0u32,
            }, false -> 0u32,
        };
        outcome
    }
    machine main() crashes? Trap {
        mutable row: [u32; 3] = [0u32,0u32,0u32];
        let changed: u32 = overwrite(@mutable row[..], 0u64);
        transition changed == 47u32 && row[1u64] == 47u32 {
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

#[test]
fn a_linear_slice_move_must_restore_the_same_selector() {
    let source = r#"data Token [linear] { id: u32; }
machine repair(items: @mutable [Token], index: u64, other: u64)
requires index < items.length
requires other < items.length
{
    let token: Token = move items[index];
    items[index] = move token;
}
machine main() crashes? Trap {
    mutable row: [Token; 2] = [Token { id: 11u32 }, Token { id: 22u32 }];
    repair(@mutable row[..], 1u64, 0u64);
    let Token { id as first } = move row[0];
    let Token { id as second } = move row[1];
    transition first == 11u32 && second == 22u32 {
        true -> {}, false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
    for (invalid, reason) in [
        (
            source.replace("items[index] =", "items[other] ="),
            "open vacancy",
        ),
        (
            source.replace("@mutable ", "@"),
            "non-mutable borrowed storage",
        ),
    ] {
        let (output, report) = program::invoke(&invalid, &["--check"]);
        assert_eq!(output.status.code(), Some(1), "{report}");
        assert!(
            report.contains(reason) && !report.contains("ForeignIdentity"),
            "{report}"
        );
    }
}

#[test]
fn an_indexed_record_store_zeroes_omitted_fields_only_at_the_checked_selector() {
    let source = r#"data Frame [copy] { original: u32; collection: u32; }

machine descend(stack: @mutable [Frame], depth: u64, current: u32)
    requires depth < stack.length
{
    stack[depth] = Frame { original: current, .. };
}

machine main() crashes? Trap {
    mutable stack: [Frame; 2] = [
        Frame { original: 1u32, collection: 2u32 },
        Frame { original: 3u32, collection: 4u32 }
    ];
    descend(@mutable stack[..], 1u64, 7u32);
    transition stack[0].original == 1u32 && stack[0].collection == 2u32
            && stack[1].original == 7u32 && stack[1].collection == 0u32 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    program::assert_silent_return(source);

    let unchecked = source.replace("stack[depth] =", "stack[depth +% 1u64] =");
    let (output, report) = program::invoke(&unchecked, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        (report.contains("bound") || report.contains("extent"))
            && !report.contains("internal compiler error"),
        "{report}"
    );
}
