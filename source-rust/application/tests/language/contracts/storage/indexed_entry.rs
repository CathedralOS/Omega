// A runtime selector refers to the same array at two distinct points.
// Changing the store to hit the observed cell must invalidate preservation.
use super::program;

#[test]
fn fixed_suffix_writes_preserve_an_arbitrary_word_in_the_prefix() {
    let source = r"
machine store(bytes: @mutable [u8; 16], earlier [erased]: u64)
    requires earlier < 12
    ensures bytes[earlier] == old(bytes[earlier])
{
    bytes[12] = 1;
    bytes[13] = 2;
    bytes[15] = 3;
}

machine main() {
    mutable bytes: [u8; 16];
    store(@mutable bytes, 0);
}";
    program::assert_silent_return(source);
    for broken in [
        source.replace("earlier < 12", "earlier <= 12"),
        source.replace("bytes[13] = 2", "bytes[11] = 2"),
    ] {
        let (output, report) = program::invoke(&broken, &["--check", "--verify"]);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains("cannot prove ensures"), "{report}");
    }
}

#[test]
fn directly_bounded_input_indices_follow_their_selector_equality() {
    let source = r"
machine observe(left: @[u32; 16], right: @[u32; 16], position: u64, source [erased]: u64)
    requires position >= 1 && position < 16 && source < 16
    requires source == position - 1
    ensures left[source] == left[position - 1]
{
}

machine main() {
    mutable left: [u32; 16];
    mutable right: [u32; 16];
    observe(@left, @right, 5, 4);
}";
    program::assert_silent_return(source);
    for broken in [
        source.replace("== left[position - 1]", "== right[position - 1]"),
        source.replace("== left[position - 1]", "== left[position]"),
    ] {
        let (output, report) = program::invoke(&broken, &["--check", "--verify"]);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains("cannot prove ensures"), "{report}");
    }
}

const INCREMENT_PREFIX: &str = r"
machine extend(words: @mutable [u32; 16], position: u64, prior [erased]: u64, selected [erased]: u64, source [erased]: u64)
    requires position >= 1 && position < 16
    requires prior < position && selected >= 1 && selected < 16 && source < 16 && source == selected - 1
    requires position <= selected || words[selected] == words[source] +% 1
    ensures words[prior] == old(words[prior])
    ensures words[position] == old(words[position - 1]) +% 1
    ensures position + 1 <= selected || words[selected] == old(words[source]) +% 1
    ensures position + 1 <= selected || words[source] == old(words[source])
{
    let preceding: u32 = words[position - 1];
    words[position] = preceding +% 1;
}

machine fill(words: @mutable [u32; 16], position: u64, prior [erased]: u64, selected [erased]: u64, source [erased]: u64)
    requires position >= 1 && position <= 16
    requires prior < position && selected >= 1 && selected < 16 && source < 16 && source == selected - 1
    requires position <= selected || words[selected] == words[source] +% 1
    ensures words[prior] == old(words[prior])
    ensures words[selected] == words[source] +% 1
    terminates by 16 - position
{
    transition {
        position < 16 -> next(words, position, prior, selected, source),
        _ -> {}
    }

    machine next(words: @mutable [u32; 16], position: u64, prior [erased]: u64, selected [erased]: u64, source [erased]: u64)
        requires position >= 1 && position < 16
        requires prior < position && selected >= 1 && selected < 16 && source < 16 && source == selected - 1
        requires position <= selected || words[selected] == words[source] +% 1
        ensures words[prior] == old(words[prior])
        ensures words[selected] == words[source] +% 1
        terminates by 16 - position
    {
        extend(words, position, prior, selected, source);
        fill(words, position + 1, prior, selected, source)
    }
}

machine main() {
    mutable words: [u32; 16];
    fill(@mutable words, 1, 0, 5, 4);
}";

#[test]
fn a_recurrence_can_extend_one_prefix_while_preserving_an_earlier_word() {
    program::assert_silent_return(INCREMENT_PREFIX);
}

#[test]
fn a_different_recurrence_cannot_use_the_same_entry_names() {
    let wrong = INCREMENT_PREFIX
        .replace("preceding +% 1", "preceding +% 2")
        .replace(
            "old(words[position - 1]) +% 1",
            "old(words[position - 1]) +% 2",
        );
    let (output, report) = program::invoke(&wrong, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn a_named_indexed_postcondition_keeps_a_resultless_store_executable() {
    let source = r"
use {omega}/language/core/proof/foundation.omg as proof;

let at_cell(bytes: @[u8; 64], position: u64, expected: u8): |proof|::Strict<0> =
    bytes[position] == expected;

machine write(bytes: @mutable [u8; 64], position: u64, value: u8)
    requires position < 64
    ensures at_cell(bytes, position, value)
{
    bytes[position] = value;
}

machine check_value(value: u8) crashes? Trap {
    transition value == 7 { true -> {}, false -> { crash Trap; } }
}

machine main() crashes? Trap {
    mutable bytes: [u8; 64];
    write(@mutable bytes, 5, 7);
    check_value(bytes[5]);
}";
    program::assert_silent_return(source);
    let wrong = source.replace("bytes[position] = value", "bytes[position] = 0");
    let (output, report) = program::invoke(&wrong, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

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

const GUARDED: &str = r"
machine touch(words: @mutable [u32; 16], selected [erased]: u64, index: u64, value: u32)
    requires selected < 16 && index < 16
    requires index == selected || words[selected] == value
    ensures words[selected] == value
{
    words[index] = value;
}

machine main() {
    mutable words: [u32; 16];
    touch(@mutable words, 5, 5, 1234);
}";

#[test]
fn only_the_matching_index_can_use_the_stored_value() {
    program::assert_silent_return(GUARDED);
    program::assert_silent_return(&GUARDED.replace("selected [erased]", "selected"));
    let bad_store = GUARDED.replace("words[index] = value", "words[index] = 0");
    let missing_prior =
        GUARDED.replace("requires index == selected || words[selected] == value", "");
    for source in [bad_store, missing_prior] {
        let (output, report) = program::invoke(&source, &["--check", "--verify"]);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains("cannot prove ensures"), "{report}");
    }
}

#[test]
fn the_store_advances_a_prefix_for_any_selected_word() {
    let source = GUARDED
        .replace("index == selected ||", "index <= selected ||")
        .replace(
            "ensures words[selected]",
            "ensures index + 1 <= selected || words[selected]",
        );
    program::assert_silent_return(&source);
    let skipped = source.replace("ensures index + 1", "ensures index + 2");
    let (output, report) = program::invoke(&skipped, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn a_complete_prefix_supplies_the_invocation_selector_at_return() {
    let source = r"
machine fill(words: @mutable [u32; 16], selected [erased]: u64, index: u64, value: u32)
    requires selected < 16 && index <= 16
    requires index <= selected || words[selected] == value
    ensures words[selected] == value
    terminates by 16 - index
{
    transition {
        index < 16 -> step(words, selected, index, value),
        _ -> {}
    }
    machine step(words: @mutable [u32; 16], selected [erased]: u64, index: u64, value: u32)
        requires selected < 16 && index < 16
        requires index <= selected || words[selected] == value
        ensures words[selected] == value
        terminates by 16 - index
    {
        words[index] = value;
        fill(words, selected, index + 1, value)
    }
}

machine main() {
    mutable words: [u32; 16];
    fill(@mutable words, 5, 0, 1234);
}";
    program::assert_silent_return(source);
    let early = source.replace("index < 16 -> step", "index < 15 -> step");
    let (output, report) = program::invoke(&early, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn a_later_store_cannot_hide_the_previous_value_of_a_distinct_cell() {
    let source = GUARDED.replace(
        "words[index] = value;",
        "words[0] = 0;\n    words[index] = value;",
    );
    let (output, report) = program::invoke(&source, &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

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

fn preserving_suffix() -> String {
    SUFFIX
        .replace(", saved: u8", "")
        .replace("requires bytes[earlier] == saved", "")
        .replace("== saved", "== old(bytes[earlier])")
        .replace(", saved)", ")")
        .replace("let saved: u8 = bytes[1];", "")
}

#[test]
fn a_recursive_call_uses_the_postcondition_for_the_forwarded_index() {
    let helper = PRESERVE.split_once("machine main").unwrap().0;
    let suffix = preserving_suffix().replace(
        "bytes[position] = value;",
        "write_later(bytes, position, earlier, value);",
    );
    program::assert_silent_return(&format!("{helper}{suffix}"));
    let overwrite = helper
        .replace(
            "ensures bytes[earlier] == old(bytes[earlier])",
            "ensures bytes[earlier] == value",
        )
        .replace("bytes[index] = value", "bytes[earlier] = value");
    let (output, report) =
        program::invoke(&format!("{overwrite}{suffix}"), &["--check", "--verify"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove ensures"), "{report}");
}

#[test]
fn an_inferred_input_snapshot_is_rechecked_on_every_arrival() {
    let without_saved = preserving_suffix();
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
    // Keep the selector in bounds even at the terminal position so the
    // failure is the overlapping store, not formation of the contract.
    let overlap = SUFFIX.replace("earlier < position", "earlier < 64 && earlier <= position");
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
