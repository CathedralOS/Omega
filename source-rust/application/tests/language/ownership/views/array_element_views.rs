// We verify explicit fixed-array views (`@array[..]` and `@mutable array[..]`)
// across concrete and const-generic lengths, generic inference, access
// discipline, and implicit-coercion diagnostics (`wiki/spec/language/expressions.md#views-of-a-fixed-array`).

#[path = "../../../support/observations.rs"]
mod observations;
use observations::project;

use platform_custody::temporary_directory::TemporaryDirectory;

const BUILD: &str = "use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"array_element_views\" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
";

fn stage(name: &str, main_source: &str) -> TemporaryDirectory {
    project::stage(name, &[("build.omg", BUILD), ("main.omg", main_source)])
}

#[test]
fn fixed_array_extents_keep_the_selected_constant_and_generic_parameter_distinct() {
    for (width, accepted) in [(2, true), (2048, false)] {
        let main_source = format!(
            r#"
use unrelated.omg;
use vector.omg;
machine main() {{
    let n: u64 = |unrelated|::N;
    let pair: |vector|::Vector<u8, 2> = |vector|::pair();
    let values: [u8; {width}] = pair.values;
}}"#
        );
        let scratch = project::stage(
            "array-extent-owner",
            &[
                ("main.omg", main_source.as_str()),
                ("unrelated.omg", "public const N: u64 = 2048;"),
                (
                    "vector.omg",
                    r#"
public data Vector<T, const N: u64> { values: [T; N]; }
public machine pair() -> Vector<u8, 2> {
    Vector { values: [1u8, 2u8] }
}"#,
                ),
            ],
        );
        let (output, report) = observations::run(&scratch, &["--check"], &["main.omg"]);
        assert_eq!(output.status.success(), accepted, "{report}");
        if !accepted {
            assert!(report.contains("TypeMismatch"), "{report}");
        }
    }
}

/// Full-range shared and mutable views establish exact length `N` across calls,
/// locals, assignments, struct fields, state transfers, returns, and fields of
/// structs, and writes through `@mutable array[..]` update only the target
/// element of the backing array on both Psi and native execution.
#[test]
fn explicit_fixed_array_views_establish_length_and_write_backing_across_positions() {
    let main_source = r#"
data SharedHolder<'a> { view: @'a [u8]; }
data MutHolder<'a> { view: @'a mutable [u8]; }
data Packet { bytes: [u8; 38]; }

machine require_38(buffer: @[u8]) -> u64
requires buffer.length == 38
{
    (buffer[0] as u64) + (buffer[1] as u64) + (buffer[37] as u64)
}

machine set_second(buffer: @mutable [u8], value: u8)
requires buffer.length == 38
{
    buffer[1] = value;
}

machine borrow_whole<'a>(bytes: @'a [u8; 38]) -> @'a [u8]
ensures result.length == 38
{
    @bytes[..]
}

machine borrow_whole_mut<'a>(bytes: @'a mutable [u8; 38]) -> @'a mutable [u8]
ensures result.length == 38
{
    @mutable bytes[..]
}

machine sum_words(words: @[u32]) -> u64
requires words.length == 4
{
    (words[0] as u64) + (words[3] as u64)
}

machine set_word(words: @mutable [u32], value: u32)
requires words.length == 4
{
    words[2] = value;
}

machine transfer_check(buffer: @[u8]) -> u64
requires buffer.length == 38
{
    transition {
        _ -> finish(buffer)
    }
    machine finish(view: @[u8]) -> u64
    requires view.length == 38
    {
        view.length
    }
}

public machine main() crashes? Trap {
    mutable bytes: [u8; 38];
    bytes[0] = 3u8;
    bytes[1] = 4u8;
    bytes[2] = 5u8;
    bytes[37] = 9u8;

    // Call argument + writeback to backing storage without disturbing neighbours.
    set_second(@mutable bytes[..], 40u8);
    let after_call: u64 = require_38(@bytes[..]);

    // Local initializer and assignment.
    mutable local_view: @[u8] = @bytes[..];
    let from_local: u64 = require_38(local_view);
    local_view = @bytes[..];
    let from_assigned: u64 = require_38(local_view);

    // Struct field (shared and mutable).
    let shared_holder: SharedHolder = SharedHolder { view: @bytes[..] };
    let from_field: u64 = require_38(shared_holder.view);
    let mut_holder: MutHolder = MutHolder { view: @mutable bytes[..] };
    set_second(mut_holder.view, 42u8);

    // Returned views from borrowed fixed-array parameters with exact length ensures.
    let returned_mut: @mutable [u8] = borrow_whole_mut(@mutable bytes);
    set_second(returned_mut, 44u8);
    let returned_shared: @[u8] = borrow_whole(@bytes);
    let from_return: u64 = require_38(returned_shared);

    // Struct-field fixed array backing.
    mutable packet: Packet = Packet { .. };
    packet.bytes[0] = 1u8;
    packet.bytes[37] = 2u8;
    set_second(@mutable packet.bytes[..], 7u8);
    let from_packet: u64 = require_38(@packet.bytes[..]);

    // State transfer.
    let from_transfer: u64 = transfer_check(@bytes[..]);

    // Local fixed-array reference backing (`@[u8; 38]` and `@mutable [u8; 38]`).
    let mut_ref: @mutable [u8; 38] = @mutable bytes;
    set_second(@mutable mut_ref[..], 46u8);
    let shared_ref: @[u8; 38] = @bytes;
    let from_ref: u64 = require_38(@shared_ref[..]);

    // Non-byte fixed arrays `[u32; 4]`.
    mutable words: [u32; 4] = [10u32, 20u32, 30u32, 40u32];
    set_word(@mutable words[..], 99u32);
    let word_sum: u64 = sum_words(@words[..]);

    transition after_call == 52u64
        && from_local == 52u64
        && from_assigned == 52u64
        && from_field == 52u64
        && from_return == 56u64
        && from_ref == 58u64
        && bytes[0] == 3u8
        && bytes[1] == 46u8
        && bytes[2] == 5u8
        && bytes[37] == 9u8
        && from_packet == 10u64
        && from_transfer == 38u64
        && word_sum == 50u64
        && words[2] == 99u32
    {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(
        || stage("array-views-positions", main_source),
        &["build.omg"],
    );
}

/// Symbolic const-generic extents (`const N: u64`) establish `view.length == N`
/// for both byte arrays and typed arrays, and reject out-of-bounds `view[N]`.
#[test]
fn const_generic_fixed_array_views_establish_symbolic_length_and_reject_oob() {
    let positive = r#"
machine require_n<const N: u64>(view: @[u8]) -> u64
requires view.length == N
ensures result == N
{
    view.length
}

machine touch_n<const N: u64>(view: @mutable [u8])
requires view.length == N && N > 0
{
    view[0] = 11u8;
}

machine check_bytes<const N: u64>(bytes: @mutable [u8; N]) -> u64
requires N > 0 && N < 1000
{
    touch_n::<N>(@mutable bytes[..]);
    let view: @[u8] = @bytes[..];
    require_n::<N>(view) + (view[0] as u64)
}

machine require_words_n<const N: u64>(view: @[u32]) -> u64
requires view.length == N
ensures result == N
{
    view.length
}

machine check_words<const N: u64>(words: @[u32; N]) -> u64
requires N > 0 && N < 1000
{
    let view: @[u32] = @words[..];
    require_words_n::<N>(view) + (view[0] as u64)
}

public machine main() crashes? Trap {
    mutable bytes: [u8; 5] = [1u8, 2u8, 3u8, 4u8, 5u8];
    let b: u64 = check_bytes::<5>(@mutable bytes);
    let words: [u32; 3] = [7u32, 8u32, 9u32];
    let w: u64 = check_words::<3>(@words);
    transition b == 16u64 && bytes[0] == 11u8 && bytes[1] == 2u8 && w == 10u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(
        || stage("array-views-const-generic", positive),
        &["build.omg"],
    );

    // Negative twins: out-of-bounds `view[N]` on concrete and const-generic views,
    // and subrange `bytes[..37]` against `requires buffer.length == 38`.
    for (name, main_source, expected_error) in [
        (
            "concrete-oob",
            "public machine main() { mutable bytes: [u8; 38]; let view: @[u8] = @bytes[..]; let _x: u8 = view[38]; }",
            "cannot prove",
        ),
        (
            "short-subrange",
            "machine require_38(buffer: @[u8]) -> u64 requires buffer.length == 38 { buffer.length }
public machine main() {
    mutable bytes: [u8; 38];
    _ = require_38(@bytes[..37]);
}",
            "cannot prove requires contract",
        ),
        (
            "const-generic-oob-bytes",
            "machine bad<const N: u64>(bytes: @[u8; N]) -> u8 {
    let view: @[u8] = @bytes[..];
    view[N]
}
public machine main() {
    let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    _ = bad::<4>(@bytes);
}",
            "cannot prove",
        ),
        (
            "const-generic-oob-words",
            "machine bad<const N: u64>(words: @[u32; N]) -> u32 {
    let view: @[u32] = @words[..];
    view[N]
}
public machine main() {
    let words: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    _ = bad::<4>(@words);
}",
            "cannot prove",
        ),
    ] {
        let scratch = stage(name, main_source);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{name}: {report}");
        assert!(
            report.contains(expected_error),
            "{name}: expected `{expected_error}` in:\n{report}"
        );
    }
}

/// Zero-length fixed arrays form empty views with `view.length == 0`, reject
/// element indexing, and cannot return a view of local storage.
#[test]
fn zero_length_fixed_array_view_is_empty_and_rejects_indexing_and_escape() {
    let positive = r#"
machine check_empty(view: @[u8]) -> u64
requires view.length == 0
{
    view.length
}
public machine main() crashes? Trap {
    let empty: [u8; 0] = [];
    let view: @[u8] = @empty[..];
    match check_empty(view) == 0u64 {
        true -> done(),
        false -> wrong()
    };
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(
        || stage("array-views-zero-length", positive),
        &["build.omg"],
    );

    for (name, main_source, expected_error) in [
        (
            "zero-length-index",
            "public machine main() { let empty: [u8; 0] = []; let view: @[u8] = @empty[..]; let _x: u8 = view[0]; }",
            "cannot prove",
        ),
        (
            "zero-length-local-escape",
            "machine escape<'a>() -> @'a [u8] { let empty: [u8; 0] = []; @empty[..] }
public machine main() { _ = escape(); }",
            "Storage for `empty` does not outlive the call",
        ),
        (
            "nonempty-local-escape",
            "machine escape<'a>() -> @'a [u8] { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; @bytes[..] }
public machine main() { _ = escape(); }",
            "Storage for `bytes` does not outlive the call",
        ),
    ] {
        let scratch = stage(name, main_source);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{name}: {report}");
        assert!(
            report.contains(expected_error),
            "{name}: expected `{expected_error}` in:\n{report}"
        );
    }
}

/// Generic inference sees the written view type directly: `length(@bytes[..])`
/// infers `T = u8` for `machine length<T>(items: @[T]) -> u64`, while bare
/// `length(@bytes)` does not infer a slice element type from an array borrow.
#[test]
fn generic_slice_call_infers_element_type_from_explicit_array_view() {
    let main_source = r#"
machine length<T>(items: @[T]) -> u64 {
    items.length
}
machine mut_length<T>(items: @mutable [T]) -> u64 {
    items.length
}
public machine main() crashes? Trap {
    mutable bytes: [u8; 6] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8];
    let words: [u32; 3] = [10u32, 20u32, 30u32];
    let a: u64 = length(@bytes[..]);
    let b: u64 = mut_length(@mutable bytes[..]);
    let c: u64 = length(@words[..]);
    transition a == 6u64 && b == 6u64 && c == 3u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(
        || stage("array-views-generic-infer", main_source),
        &["build.omg"],
    );

    let negative = r#"
machine length<T>(items: @[T]) -> u64 { items.length }
public machine main() {
    let bytes: [u8; 6] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8];
    _ = length(@bytes);
}
"#;
    let scratch = stage("array-views-generic-no-coercion", negative);
    let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
    assert!(!output.status.success(), "{report}");
}

/// Implicit fixed-array borrows are rejected at every receiving position
/// (calls, locals, assignments, struct fields, returns, and state transfers)
/// for both byte and non-byte arrays, pointing to `@array[..]` or
/// `@mutable array[..]`.
#[test]
fn implicit_fixed_array_borrows_diagnose_explicit_range_at_every_position() {
    let cases = [
        (
            "call-shared-bytes",
            "machine take(items: @[u8]) -> u64 { items.length }
public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; _ = take(@bytes); }",
            "@array[..]",
        ),
        (
            "call-mutable-bytes",
            "machine take(items: @mutable [u8]) -> u64 { items.length }
public machine main() { mutable bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; _ = take(@mutable bytes); }",
            "@mutable array[..]",
        ),
        (
            "call-shared-words",
            "machine take(items: @[u32]) -> u64 { items.length }
public machine main() { let words: [u32; 4] = [1u32, 2u32, 3u32, 4u32]; _ = take(@words); }",
            "@array[..]",
        ),
        (
            "call-mutable-words",
            "machine take(items: @mutable [u32]) -> u64 { items.length }
public machine main() { mutable words: [u32; 4] = [1u32, 2u32, 3u32, 4u32]; _ = take(@mutable words); }",
            "@mutable array[..]",
        ),
        (
            "call-owned-bytes",
            "machine take(items: @[u8]) -> u64 { items.length }
public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; _ = take(bytes); }",
            "@array[..]",
        ),
        (
            "call-formal-array-ref",
            "machine take(items: @[u32]) -> u64 { items.length }
machine via(words: @[u32; 4]) -> u64 { take(words) }
public machine main() { let words: [u32; 4] = [1u32, 2u32, 3u32, 4u32]; _ = via(@words); }",
            "@array[..]",
        ),
        (
            "local-shared-bytes",
            "public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let _view: @[u8] = @bytes; }",
            "@array[..]",
        ),
        (
            "local-mutable-bytes",
            "public machine main() { mutable bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let _view: @mutable [u8] = @mutable bytes; }",
            "@mutable array[..]",
        ),
        (
            "local-shared-words",
            "public machine main() { let words: [u32; 4] = [1u32, 2u32, 3u32, 4u32]; let _view: @[u32] = @words; }",
            "@array[..]",
        ),
        (
            "local-existing-ref",
            "public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let arr: @[u8; 4] = @bytes; let _view: @[u8] = arr; }",
            "@array[..]",
        ),
        (
            "assign-shared-bytes",
            "public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; mutable view: @[u8] = @bytes[..]; view = @bytes; }",
            "@array[..]",
        ),
        (
            "field-shared-bytes",
            "data Holder<'a> { view: @'a [u8]; }
public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let _h: Holder = Holder { view: @bytes }; }",
            "@array[..]",
        ),
        (
            "field-mutable-bytes",
            "data Holder<'a> { view: @'a mutable [u8]; }
public machine main() { mutable bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let _h: Holder = Holder { view: @mutable bytes }; }",
            "@mutable array[..]",
        ),
        (
            "return-shared-bytes",
            "machine bad<'a>(bytes: @'a [u8; 4]) -> @'a [u8] { bytes }
public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; _ = bad(@bytes); }",
            "@array[..]",
        ),
        (
            "return-mutable-bytes",
            "machine bad<'a>(bytes: @'a mutable [u8; 4]) -> @'a mutable [u8] { @mutable bytes }
public machine main() { mutable bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; _ = bad(@mutable bytes); }",
            "@mutable array[..]",
        ),
        (
            "state-transfer-mutable-bytes",
            "public machine main() {
    mutable bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    transition { _ -> sink(@mutable bytes) }
    machine sink(items: @mutable [u8]) {}
}",
            "@mutable array[..]",
        ),
    ];

    for (name, main_source, expected_hint) in cases {
        let scratch = stage(name, main_source);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{name}: {report}");
        assert!(
            report.contains(expected_hint),
            "{name}: expected `{expected_hint}` in:\n{report}"
        );
    }
}

/// Access discipline: bare `bytes[..]` cannot form a mutable view, and a
/// mutable view cannot be formed through a shared ancestor.
#[test]
fn fixed_array_view_access_discipline_rejects_mutable_upgrades() {
    for (name, main_source, expected_error) in [
        (
            "bare-range-to-mut-param",
            "machine take(items: @mutable [u8]) {}
public machine main() { mutable bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; take(bytes[..]); }",
            "lends only immutable access",
        ),
        (
            "bare-range-to-mut-local",
            "public machine main() { mutable bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let _view: @mutable [u8] = bytes[..]; }",
            "lends only immutable access",
        ),
        (
            "mut-view-under-shared-formal",
            "machine take(items: @mutable [u8]) {}
machine bad(bytes: @[u8; 4]) { take(@mutable bytes[..]); }
public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; bad(@bytes); }",
            "a mutable array view requires exclusive access to writable backing",
        ),
        (
            "mut-view-under-immutable-local",
            "machine take(items: @mutable [u8]) {}
public machine main() { let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; take(@mutable bytes[..]); }",
            "a mutable array view requires exclusive access to writable backing",
        ),
    ] {
        let scratch = stage(name, main_source);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{name}: {report}");
        assert!(
            report.contains(expected_error),
            "{name}: expected `{expected_error}` in:\n{report}"
        );
    }
}

#[test]
fn indexed_field_view_reborrows_after_selecting_a_helper_result_or_fallback() {
    let main_source = r#"
data Name { bytes: [u8; 4]; length: u64; }
data Row { key: Name; }
data Table { rows: [Row; 2]; count: u64; }

machine name(key: @Name) -> @[u8] {
    transition key.length <= 4 {
        true -> @key.bytes[0..key.length],
        false -> @key.bytes[0..0]
    }
}

machine read(bytes: @[u8]) -> u8 {
    transition bytes.length > 0 {
        true -> bytes[0],
        false -> 0
    }
}

machine show(table: @Table, index: u64) -> u8 {
    let path: @[u8] = match index < table.count && index < 2 {
        true -> name(@table.rows[index].key),
        false -> "none"
    };
    read(path)
}

public machine main() crashes? Trap {
    mutable table: Table;
    table.count = 2;
    table.rows[1].key.length = 1;
    table.rows[1].key.bytes[0] = 42;
    match show(@table, 1) == 42 && show(@table, 2) == 110 {
        true -> {},
        false -> { crash Trap; }
    };
}
"#;
    observations::assert_silent_return(
        || stage("selected-indexed-field-view", main_source),
        &["build.omg"],
    );

    let full = main_source
        .replace(
            r#"machine name(key: @Name) -> @[u8] {
    transition key.length <= 4 {
        true -> @key.bytes[0..key.length],
        false -> @key.bytes[0..0]
    }
}"#,
            r#"machine whole(key: @Name) -> @[u8] {
    @key.bytes[..]
}"#,
        )
        .replace(
            "name(@table.rows[index].key)",
            "whole(@table.rows[index].key)",
        );
    observations::assert_silent_return(
        || stage("selected-whole-field-view", &full),
        &["build.omg"],
    );

    for source in [main_source, full.as_str()] {
        let disjoint = source
            .replace("table: @Table", "table: @mutable Table")
            .replace("show(@table,", "show(@mutable table,")
            .replace("    read(path)", "    table.count = 2;\n    read(path)");
        observations::assert_silent_return(
            || stage("selected-view-disjoint-write", &disjoint),
            &["build.omg"],
        );
        let overlap = disjoint.replacen("table.count = 2;", "table.rows[1].key.bytes[0] = 9;", 1);
        let scratch = stage("selected-view-overlap", &overlap);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("storage is changed while a conflicting reference remains live"),
            "{report}"
        );
    }
}

#[test]
fn returned_window_keeps_the_indexed_outer_field_across_an_erased_inner_index() {
    let main_source = r#"
data Label { bytes: [u8; 2]; length: u64; }
data Labels { entries: [Label; 2]; selected: u64; }
data Row { labels: Labels; }

machine title(label: @Label) -> @[u8] {
    transition label.length <= 2 {
        true -> @label.bytes[0..label.length],
        false -> ""
    }
}

machine select(labels: @Labels) -> @[u8] {
    let selected: u64 = labels.selected;
    transition selected < 2 {
        true -> title(@labels.entries[selected]),
        false -> ""
    }
}

machine read(value: @[u8]) -> u8 {
    transition value.length > 0 { true -> value[0], false -> 0 }
}

machine first(rows: @[Row], index: u64) -> u8 {
    let outcome: u8 = match index < rows.length {
        true -> {
            let labels: @Labels = @rows[index].labels;
            read(select(labels))
        },
        false -> 0
    };
    outcome
}

public machine main()
    crashes? Trap {
    mutable rows: [Row; 2];
    rows[0].labels.selected = 0;
    rows[0].labels.entries[0].length = 1;
    rows[0].labels.entries[0].bytes[0] = 17;
    rows[1].labels.selected = 1;
    rows[1].labels.entries[1].length = 1;
    rows[1].labels.entries[1].bytes[0] = 42;
    match first(@rows[..], 0) == 17 && first(@rows[..], 1) == 42 && first(@rows[..], 2) == 0 {
        true -> {},
        false -> {
            crash Trap;
        }
    };
}
"#;
    observations::assert_silent_return(
        || stage("nested-indexed-field-window", main_source),
        &["build.omg"],
    );

    let held = main_source
        .replace("rows: @[Row]", "rows: @mutable [Row]")
        .replace("first(@rows", "first(@mutable rows")
        .replace(
            "read(select(labels))",
            "let selected: @[u8] = select(labels);
            read(selected)",
        );
    observations::assert_silent_return(
        || stage("nested-indexed-field-held", &held),
        &["build.omg"],
    );
    let conflict = held.replace(
        "read(selected)",
        "rows[index].labels.entries[0].bytes[0] = 99;
            read(selected)",
    );
    let scratch = stage("nested-indexed-field-conflict", &conflict);
    let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("borrow one place as both mutable and read-only")
            && report.contains("conflicting loans"),
        "{report}"
    );
}

#[test]
fn mutable_view_reborrows_as_shared_after_recursive_transfer() {
    // The back edge carries the mutable view into another block. Each read
    // lends that same backing to a shared parameter, then mutation continues.
    let main_source = r#"
machine head(input: @[u16]) -> u16 {
    transition input.length > 0 { true -> (input[0]), false -> 0 }
}
machine visit(input: @mutable [u16], count: u64) -> u16 terminates by count {
    transition count > 0 && input.length > 0 {
        true -> visit_advance(input, count),
        false -> head(input)
    }

    machine visit_advance(input: @mutable [u16], count: u64) -> u16 terminates by count
        requires count > 0 && input.length > 0 {
            let value: u16 = head(input);
            input[0] = value +% 1;
            visit(input, count - 1)
        }
}
machine main() crashes? Trap {
    mutable input: [u16; 1] = [7];
    let value: u16 = visit(@mutable input[..], 3);
    transition value == 10 { true -> {}, false -> { crash Trap; } }
}
"#;
    observations::assert_silent_return(
        || stage("array-view-reborrow-after-transfer", main_source),
        &["build.omg"],
    );
}
