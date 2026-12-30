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
fn a_computed_selector_names_the_value_before_the_first_store() {
    let source = r"
machine copy_prior(words: @mutable [u32; 64], position: u64)
    requires position > 0 && position < 64
    ensures words[position] == old(words[position - 1])
{
    words[position] = words[position - 1];
}

machine main() {
    mutable words: [u32; 64];
    copy_prior(@mutable words, 5);
}";
    program::assert_silent_return(source);
    let changed = source.replace(
        "    words[position] =",
        "    words[position - 1] = 2;\n    words[position] =",
    );
    let (output, report) = program::invoke(&changed, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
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
    assert!(report.contains("contract index is not proved"), "{report}");
}

// Two heads forward the selector. Every arrival must establish the
// correspondence to the original byte, including the first call to step.
const SUFFIX: &str = r"
machine fill_suffix(bytes: @mutable [u8; 64], position: u64, earlier: u64, value: u8, saved: u8)
    requires earlier < position && position <= 64
    requires bytes[earlier] == saved
    ensures bytes[earlier] == saved
    terminates by 64 - position
{
    transition {
        position == 64 -> {},
        _ -> step(bytes, position, earlier, value, saved)
    }

    machine step(bytes: @mutable [u8; 64], position: u64, earlier: u64, value: u8, saved: u8)
        requires earlier < position && position < 64
        requires bytes[earlier] == saved
        ensures bytes[earlier] == saved
        terminates by 64 - position
    {
        bytes[position] = value;
        fill_suffix(bytes, position + 1, earlier, value, saved)
    }
}

machine main() {
    mutable bytes: [u8; 64];
    let saved: u8 = bytes[1];
    fill_suffix(@mutable bytes, 5, 1, 7, saved);
}";

#[test]
fn a_forwarded_selector_keeps_the_header_snapshot_across_disjoint_writes() {
    program::assert_silent_return(SUFFIX);
}

#[test]
fn an_inferred_input_snapshot_is_rechecked_on_every_arrival() {
    let without_saved = SUFFIX
        .replace(", saved: u8", "")
        .replace("requires bytes[earlier] == saved", "")
        .replace("== saved", "== old(bytes[earlier])")
        .replace(", saved)", ")")
        .replace("let saved: u8 = bytes[1];", "");
    program::assert_silent_return(&without_saved);
    let overwritten = without_saved.replace("bytes[position] = value", "bytes[earlier] = value");
    let (output, report) = program::invoke(&overwritten, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn erased_snapshot_inputs_follow_their_own_arrival_arguments() {
    let erased = SUFFIX
        .replace("earlier: u64", "earlier [erased]: u64")
        .replace("saved: u8)", "saved [erased]: u8)");
    program::assert_silent_return(&erased);
    let changed = erased.replace(
        "fill_suffix(bytes, position + 1, earlier,",
        "fill_suffix(bytes, position + 1, 0,",
    );
    let (output, report) = program::invoke(&changed, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires"), "{report}");
}

#[test]
fn an_inclusive_bound_does_not_protect_the_selected_byte_on_the_backedge() {
    let overlap = SUFFIX.replace("earlier < position", "earlier <= position");
    let (output, report) = program::invoke(&overlap, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires"), "{report}");
}

#[test]
fn the_first_arrival_must_establish_the_selected_cell() {
    let changed = SUFFIX.replace("step(bytes, position, earlier,", "step(bytes, position, 0,");
    let (output, report) = program::invoke(&changed, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires"), "{report}");
}
