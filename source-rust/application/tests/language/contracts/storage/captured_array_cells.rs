// We check that nested slice views track their captured offsets into the backing array so reads and writes through a tail update only the selected cell.

use super::program;

const SOURCE: &str = r"
machine first(values: @[u32]) -> u32
requires 0u64 < values.length
requires values[0u64] == 47u32 { values[0u64] }
machine byte(values: @[u8], i: u64) -> u8
requires i < values.length
requires values[i] == 47u8 { values[i] }
machine main() crashes? Trap {
    mutable words: [u32; 4] = [0u32, 13u32, 23u32, 19u32];
    words[2u64] = 47u32;
    let outer: @[u32] = @words[1u64..];
    let inner: @[u32] = @outer[1u64..];
    let bytes: [u8; 3] = [23u8, 47u8, 0u8];
    match first(inner) == 47u32 && byte(@bytes[..], 1u64) == 47u8 {
        true -> {}, false -> { crash Trap; },
    };
}";

#[test]
fn a_nested_view_selects_the_current_backing_element() {
    program::assert_silent_return(SOURCE);
}

#[test]
fn a_neighboring_element_cannot_supply_the_read() {
    let shifted = SOURCE.replace("@outer[1u64..]", "@outer[2u64..]");
    let (output, report) = program::invoke(&shifted, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("call first from main") && report.contains("== 47"),
        "{report}"
    );
}

#[test]
fn a_write_through_a_tail_updates_just_its_selected_cell() {
    let source = r"
machine take(values: @[u32], i: u64) -> u32
requires i < values.length
requires values[i] == 47u32 { values[i] }
machine main() crashes? Trap {
    mutable cells: [u32; 3] = [13u32, 47u32, 19u32];
    mutable tail: @mutable [u32] = @mutable cells[1u64..];
    tail[1u64] = 47u32;
    match take(tail, 0u64) == 47u32 && take(tail, 1u64) == 47u32 {
        true -> {}, false -> { crash Trap; },
    };
}";
    program::assert_silent_return(source);
    let stale = source.replace("tail[1u64] = 47u32", "tail[0u64] = 19u32");
    let (output, report) = program::invoke(&stale, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("call take from main") && report.contains("== 47"),
        "{report}"
    );
}
