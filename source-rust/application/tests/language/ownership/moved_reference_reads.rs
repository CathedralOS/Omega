//! A read through a moved-from reference is refused as a use after move.
//!
//! The value the read would come from was transferred, so the reference
//! analysis has no origin for it. The affine check still names that use as a
//! definite error, and the program is refused for it rather than as a
//! construct the checker does not support yet.

use super::program;

const MOVED: &str = "owned storage is used after its value was transferred or consumed";

#[test]
fn writing_through_a_reference_after_handing_it_off_is_a_use_after_move() {
    let source = r"machine main() crashes? Trap {
    let mutable backing: i64 = 17;
    let original: @mutable i64 = @mutable backing;
    let child: @mutable i64 = original;
    $child = 41;
    transition $child == 41 { true -> {}, false -> { crash Trap; } }
}";
    program::assert_silent_return(source);
    let moved = source.replace("    $child = 41;", "    $original = 7;\n    $child = 41;");
    let (output, report) = program::invoke(&moved, &["--check"]);
    assert!(
        !output.status.success() && report.contains(MOVED) && report.contains("main.omg:5:5"),
        "{report}"
    );
}

#[test]
fn borrowing_a_payload_in_an_unselected_arm_is_a_use_after_move() {
    let source = r"data Found<'input> { case Missing; case Bytes(value: @'input [u8]); }
machine find<'input>(input: @'input [u8]) -> Found<'input> {
    transition input.length > 0u64 {
        true -> Found::Bytes { value: @input[..] },
        false -> Found::Missing
    }
}
machine count(bytes: @[u8]) -> u64 { bytes.length }
machine inspect(input: @[u8]) -> u64 {
    let result: Found = find(input);
    transition result {
        Found::Bytes { value } -> count(value),
        Found::Missing -> 0u64
    }
}
machine main() crashes? Trap {
    let bytes: [u8; 3] = [11u8, 29u8, 47u8];
    transition inspect(@bytes[..]) == 3u64 { true -> {}, false -> { crash Trap; } }
}";
    program::assert_silent_return(source);
    let unselected = source.replace(
        "Found::Missing -> 0u64",
        "Found::Missing -> count(result.value)",
    );
    let (output, report) = program::invoke(&unselected, &["--check"]);
    assert!(
        !output.status.success() && report.contains(MOVED) && report.contains("main.omg:13:40"),
        "{report}"
    );
}
