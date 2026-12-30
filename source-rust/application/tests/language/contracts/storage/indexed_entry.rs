// A runtime selector refers to the same array at two distinct points.
// Changing the store to hit the observed cell must invalidate preservation.
use super::program;

const PRESERVE: &str = r"
machine write_later(bytes: @mutable [u8; 64], index: u64, earlier: u64, value: u8)
    requires earlier < index && index < 64
    ensures bytes[earlier] == old(bytes[earlier])
{
    bytes[index] = value;
}

machine main() {
    mutable bytes: [u8; 64];
    write_later(@mutable bytes, 5, 1, 7);
}";

#[test]
fn a_write_above_the_selected_input_preserves_its_entry_byte() {
    program::assert_silent_return(PRESERVE);
}

#[test]
fn a_proof_only_selector_still_needs_a_disjoint_write() {
    let erased = PRESERVE.replace("earlier: u64", "earlier [erased]: u64");
    program::assert_silent_return(&erased);
    let overlap = erased.replace("earlier < index", "earlier <= index");
    let (output, report) = program::invoke(&overlap, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn a_subsequent_call_observes_the_byte_written_by_its_caller() {
    let caller = PRESERVE.replace(
        "machine main() {",
        r"machine replace_then_write(bytes: @mutable [u8; 64], index: u64, earlier: u64, replacement: u8)
    requires earlier < index && index < 64
    ensures bytes[earlier] == replacement
{
    bytes[earlier] = replacement;
    write_later(bytes, index, earlier, 3);
}

machine main() {",
    ).replace(
        "write_later(@mutable bytes, 5, 1, 7);",
        "replace_then_write(@mutable bytes, 5, 1, 7);",
    );
    program::assert_silent_return(&caller);
    let stale = caller.replace("== replacement", "== old(bytes[earlier])");
    let (output, report) = program::invoke(&stale, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn an_overwrite_cannot_reuse_the_current_byte_as_its_entry_value() {
    let overwrite = PRESERVE.replace("bytes[index] = value", "bytes[earlier] = value");
    let (output, report) = program::invoke(&overwrite, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn an_unguarded_selector_cannot_read_the_entry_array() {
    let missing_bound = PRESERVE.replace("earlier < index && ", "");
    let (output, report) = program::invoke(&missing_bound, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        !report.contains("unresolved indexed projection"),
        "{report}"
    );
}
