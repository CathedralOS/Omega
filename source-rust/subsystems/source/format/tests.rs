// Unit and corpus idempotence tests for the Omega source formatter.

use super::{FormatOutcome, format_file, format_paths, format_text};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_dir_path(label: &str) -> PathBuf {
    let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "omega_source_format_{label}_{}_{id}",
        std::process::id()
    ))
}

#[test]
fn keeps_contextual_names_inside_match_expressions() {
    let input = "boundary trait Device { machine sample() requires true reaches none; }\nmachine lookup(state: @[u64], index: u64) -> u64 { let value: u64 = match index < state.length { true -> state[index], false -> 0 }; value }\n";
    let expected = "\
boundary trait Device {
    machine sample()
        requires true
        reaches none;
}

machine lookup(
    state: @[u64],
    index: u64
) -> u64 {
    let value: u64 = match index < state.length {
        true -> state[index],
        false -> 0
    };
    value
}
";
    let formatted = format_text(input).expect("format lookup");
    assert_eq!(formatted, expected);
    assert_eq!(format_text(&formatted).unwrap(), expected);
}

#[test]
fn aligns_bodies_with_their_declarations_after_clauses() {
    let input = "\
data Limit requires true { value: u32; }
machine outer() blocks? { machine registers(x: u64) requires true { } }
";
    let expected = "\
data Limit
    requires true
{
    value: u32;
}

machine outer()
    blocks?
{
    machine registers(
        x: u64
    )
        requires true
    {
    }
}
";
    let formatted = format_text(input).expect("format declaration and nested machine");
    assert_eq!(formatted, expected);
    assert_eq!(format_text(&formatted).unwrap(), expected);
}

#[test]
fn keeps_header_delimiters_out_of_trailing_clause_comments() {
    let input = "\
machine finish() reaches none // last effect
{ transition true // condition
// branches
{ true -> {}, false -> {} } }
trait Channel {machine close() requires true // final condition
; }
data Counter requires true // invariant
{ value: u32; }
";
    let expected = "\
machine finish()
    reaches none // last effect
{
    transition true // condition
    // branches
    {
        true -> {},
        false -> {}
    }
}

trait Channel {
    machine close()
        requires true // final condition
    ;
}
data Counter
    requires true // invariant
{
    value: u32;
}
";
    let formatted = format_text(input).expect("format declarations with comments");
    assert_eq!(formatted, expected);
    assert_eq!(format_text(&formatted).unwrap(), expected);
}

#[test]
fn formats_nested_assembly_machines_and_keeps_transitions_inline() {
    let input = "\
asm machine drain(count: u32) registers ecx = count {transition -> check; // enter
asm machine check terminates by ecx -> |nat|::Nat::Descending {test ecx,ecx;jz done; transition -> step; asm machine step requires ecx > 0 terminates by ecx -> |nat|::Nat::Descending {sub ecx,1; jmp check;}} // repeat
asm machine done requires ecx == 0 {ret}}
";
    let expected = "\
asm machine drain(
    count: u32
)
    registers ecx = count
{
    transition -> check; // enter

    asm machine check
        terminates by ecx -> |nat|::Nat::Descending
    {
        test ecx, ecx;
        jz done;
        transition -> step;

        asm machine step
            requires ecx > 0
            terminates by ecx -> |nat|::Nat::Descending
        {
            sub ecx, 1;
            jmp check;
        }
    } // repeat

    asm machine done
        requires ecx == 0
    {
        ret
    }
}
";
    let formatted = format_text(input).expect("format checked assembly");
    assert_eq!(formatted, expected);
    assert_eq!(format_text(&formatted).unwrap(), expected);
}

#[test]
fn formats_machine_with_vertical_params_clauses_and_hybrid_braces() {
    let input = "\
machine has_duplicate(entries: @[|types|::Import; 4], i: u64, contract: u64, prior: u64) -> bool8 requires i < 4u64 terminates by prior -> |nat|::Nat::IncreasingTo(4u64) {
    transition prior < i { true -> compare(entries, i, contract, prior), _ -> (false) }
}
";
    let expected = "\
machine has_duplicate(
    entries: @[|types|::Import; 4],
    i: u64,
    contract: u64,
    prior: u64
) -> bool8
    requires i < 4u64
    terminates by prior -> |nat|::Nat::IncreasingTo(4u64)
{
    transition prior < i {
        true -> compare(entries, i, contract, prior),
        _ -> (false)
    }
}
";
    let formatted = format_text(input).expect("format should succeed");
    assert_eq!(formatted, expected);
    assert_eq!(
        format_text(&formatted).expect("format must be idempotent"),
        expected
    );
}

#[test]
fn compacts_only_empty_transition_and_match_arms() {
    let input = "\
machine update(ready: bool8) {
    match ready { true -> {
    }, false -> { apply(); } };
    match ready { true -> { /* unchanged */ }, false -> { // nothing to do
    } };
    transition ready { true -> {
        // Deliberately idle.
    }, false -> {} }
}
";
    let expected = "\
machine update(
    ready: bool8
) {
    match ready {
        true -> {},
        false -> {
            apply();
        }
    };
    match ready {
        true -> { /* unchanged */ },
        false -> { // nothing to do
        }
    };
    transition ready {
        true -> {
            // Deliberately idle.
        },
        false -> {}
    }
}
";
    let formatted = format_text(input).expect("format should succeed");
    assert_eq!(formatted, expected);
    assert_eq!(
        format_text(&formatted).expect("format must be idempotent"),
        expected
    );
}

#[test]
fn formats_zero_arg_and_single_arg_machines_according_to_rules() {
    let input = "\
machine asdf() {}
machine with_ret() -> bool8 { true }
machine with_ret_clause() -> bool8 reaches none { true }
machine mark_tile(context: @mutable |context|::UiContext) -> bool8 { context.changed = true; true }
";
    let expected = "\
machine asdf() {
}

machine with_ret(
) -> bool8 {
    true
}

machine with_ret_clause(
) -> bool8
    reaches none
{
    true
}

machine mark_tile(
    context: @mutable |context|::UiContext
) -> bool8 {
    context.changed = true;
    true
}
";
    let formatted = format_text(input).expect("format should succeed");
    assert_eq!(formatted, expected);
    assert_eq!(
        format_text(&formatted).expect("format must be idempotent"),
        expected
    );
}

#[test]
fn preserves_comments_literals_and_touching_right_shift_operators() {
    let input = "\
// Leading module comment
use {omega}/language/core/math/nat.omg;

// Machine doc comment
public machine shift_and_mask(x: u64) -> u64 reaches none {
    // Inline step comment
    let a: u64 = (x >> 8u64) & 0x00ff_u64; // trailing comment
    let b: u64 = a >>% 1u64;
    b
}
";
    let formatted = format_text(input).expect("format should succeed");
    assert!(formatted.contains("// Leading module comment"));
    assert!(formatted.contains("// Machine doc comment"));
    assert!(formatted.contains("// Inline step comment"));
    assert!(formatted.contains("// trailing comment"));
    assert!(formatted.contains("use {omega}/language/core/math/nat.omg;"));
    assert!(formatted.contains("x >> 8u64"));
    assert!(formatted.contains("0x00ff_u64"));
    assert!(formatted.contains("a >>% 1u64"));
    assert_eq!(
        format_text(&formatted).expect("format must be idempotent"),
        formatted
    );
}

#[test]
fn strips_trailing_commas_in_record_literals_under_never_policy() {
    let input = "\
data Pair [copy] { a: u64; b: u64; }
machine make() -> Pair { Pair { a: 1u64, b: 2u64, } }
";
    let formatted = format_text(input).expect("format should succeed");
    assert!(
        formatted.contains("Pair { a: 1u64, b: 2u64 }"),
        "{formatted}"
    );
    assert_eq!(
        format_text(&formatted).expect("format must be idempotent"),
        formatted
    );
}

#[test]
fn strips_redundant_default_import_aliases_and_keeps_explicit_ones() {
    let input = "\
use {hardware}/simd/i16x16.omg as i16x16;
use bar.omg as bar;
use a/b/c.omg as c; // trailing comment
use {hardware}/simd/i16x16.omg as simd16;
use foo-baz.omg as baz;
use 01_mod.omg as mod_01;
use keep_inline.omg /* note */ as /* alias */ keep_inline;
use keep_line.omg // after omg
    as keep_line;

machine main() -> u64 {
    let x: u64 = 1u64 as u64;
    x
}
";
    let expected = "\
use {hardware}/simd/i16x16.omg;
use bar.omg;
use a/b/c.omg; // trailing comment
use {hardware}/simd/i16x16.omg as simd16;
use foo-baz.omg as baz;
use 01_mod.omg as mod_01;
use keep_inline.omg /* note */ /* alias */ ;
use keep_line.omg // after omg
    ;

machine main(
) -> u64 {
    let x: u64 = 1u64 as u64;
    x
}
";
    let formatted = format_text(input).expect("format should succeed");
    assert_eq!(formatted, expected);
    assert_eq!(
        format_text(&formatted).expect("format must be idempotent"),
        expected
    );
}

#[test]
fn malformed_source_reports_the_parse_error_without_writing() {
    let directory = temp_dir_path("syntax_error");
    std::fs::create_dir_all(&directory).unwrap();
    let file = directory.join("broken.omg");
    for source in [
        b"boundary machine flag() -> bool8 = true;".as_slice(),
        b"const BROKEN: u32 =;\n",
        b"const BROKEN: u32 = ;\n",
        b"\xff",
    ] {
        std::fs::write(&file, source).unwrap();
        let diagnostic = crate::parse_file(&file).unwrap_err();
        for check in [true, false] {
            assert_eq!(format_file(&file, check).unwrap_err(), diagnostic);
            assert_eq!(std::fs::read(&file).unwrap(), source);
        }
        if let Ok(text) = std::str::from_utf8(source) {
            let message = format_text(text).unwrap_err();
            assert_eq!(diagnostic, format!("{}:{message}", file.display()));
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn check_mode_and_in_place_write_work_on_files_and_directories() {
    let dir = temp_dir_path("dir_test");
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let file = dir.join("sample.omg");
    std::fs::write(&file, "machine f() -> bool8 { true }\n").expect("write sample");

    let check_before = format_paths(std::slice::from_ref(&dir), true).expect("check before");
    assert_eq!(check_before.checked_files, 1);
    assert_eq!(check_before.changed_files, vec![file.clone()]);

    let applied = format_file(&file, false).expect("apply format");
    assert_eq!(applied, FormatOutcome::Changed);

    let check_after = format_paths(std::slice::from_ref(&dir), true).expect("check after");
    assert_eq!(check_after.checked_files, 1);
    assert!(check_after.changed_files.is_empty());

    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn directory_traversal_skips_symlinks_cycles_and_dangling_links() {
    use std::os::unix::fs::symlink;

    let base = temp_dir_path("symlink_traversal");
    let root = base.join("project");
    let nested = root.join("nested");
    let external_dir = base.join("external");
    std::fs::create_dir_all(&nested).expect("create nested dir");
    std::fs::create_dir_all(&external_dir).expect("create external dir");

    let unformatted = "machine f() -> bool8 { true }\n";
    let inside_file = nested.join("inside.omg");
    let external_file = external_dir.join("outside.omg");
    std::fs::write(&inside_file, unformatted).expect("write inside file");
    std::fs::write(&external_file, unformatted).expect("write external file");

    // Plant a directory cycle, an out-of-tree directory link, an out-of-tree file link,
    // and a dangling symlink inside the traversed tree.
    symlink(&root, nested.join("loop_to_root")).expect("symlink cycle");
    symlink(&external_dir, root.join("external_dir_link")).expect("symlink external dir");
    symlink(&external_file, root.join("external_file_link.omg")).expect("symlink external file");
    symlink(base.join("does_not_exist.omg"), root.join("dangling.omg")).expect("dangling symlink");

    let report = format_paths(std::slice::from_ref(&root), false).expect("format project dir");
    assert_eq!(report.checked_files, 1);
    assert_eq!(report.changed_files, vec![inside_file.clone()]);
    assert_ne!(
        std::fs::read_to_string(&inside_file).expect("read formatted inside"),
        unformatted
    );
    // Out-of-tree target must remain completely untouched.
    assert_eq!(
        std::fs::read_to_string(&external_file).expect("read external"),
        unformatted
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn formats_all_bundled_library_sources_idempotently() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let library_dir = manifest_dir.join("../../../source/library");
    assert!(
        library_dir.is_dir(),
        "expected bundled library at {}",
        library_dir.display()
    );
    assert_dir_formats_idempotently(&library_dir, 50);
}

#[test]
fn formats_operator_machine_generics_lifetime_slices_and_inline_semicolons() {
    let input = "\
public machine [] read<'backing, Element [copy]>(
    items: @'backing [Element], index: u64
) -> Element
reaches none
requires index < items.length
;

public machine [..] range<'backing, Element>(
    items: @'backing [Element], start: u64, end: u64
) -> @'backing [Element]
reaches none
requires start <= end && end <= items.length
ensures result.length == end - start
;
";
    let expected = "\
public machine [] read<'backing, Element [copy]>(
    items: @'backing [Element],
    index: u64
) -> Element
    reaches none
    requires index < items.length;

public machine [..] range<'backing, Element>(
    items: @'backing [Element],
    start: u64,
    end: u64
) -> @'backing [Element]
    reaches none
    requires start <= end && end <= items.length
    ensures result.length == end - start;
";
    let formatted = format_text(input).expect("format should succeed");
    assert_eq!(formatted, expected);
    assert_eq!(
        format_text(&formatted).expect("format must be idempotent"),
        expected
    );
}

#[test]
fn formats_all_omega_compiler_and_app_sources_idempotently() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for source_relative_path in ["../../../source/subsystems", "../../../source/application"] {
        let source_dir = manifest_dir.join(source_relative_path);
        if source_dir.is_dir() {
            assert_dir_formats_idempotently(&source_dir, 1);
        }
    }
}

fn assert_dir_formats_idempotently(source_dir: &Path, minimum_source_files: usize) {
    let mut source_files = Vec::new();
    super::collect_omg_files(source_dir, &mut source_files).expect("collect .omg files");
    assert!(
        source_files.len() >= minimum_source_files,
        "expected at least {minimum_source_files} .omg files under {}, found {}",
        source_dir.display(),
        source_files.len()
    );

    for source_path in source_files {
        let source = std::fs::read_to_string(&source_path)
            .unwrap_or_else(|error| panic!("read {}: {error}", source_path.display()));
        let first_formatted_source = format_text(&source).unwrap_or_else(|error| {
            panic!("format_text failed on {}: {error}", source_path.display())
        });
        let second_formatted_source =
            format_text(&first_formatted_source).unwrap_or_else(|error| {
                panic!(
                    "second format_text failed on {}: {error}",
                    source_path.display()
                )
            });
        if first_formatted_source != second_formatted_source {
            for (line_index, (first_formatted_line, second_formatted_line)) in
                first_formatted_source
                    .lines()
                    .zip(second_formatted_source.lines())
                    .enumerate()
            {
                if first_formatted_line != second_formatted_line {
                    panic!(
                        "formatter is not idempotent on {} at line {}:\n  first:  {first_formatted_line:?}\n  second: {second_formatted_line:?}",
                        source_path.display(),
                        line_index + 1
                    );
                }
            }
            panic!(
                "formatter is not idempotent on {} (line count {} vs {})",
                source_path.display(),
                first_formatted_source.lines().count(),
                second_formatted_source.lines().count()
            );
        }
    }
}

#[test]
fn preserves_comment_order_when_inline_block_comments_precede_line_or_leading_comments() {
    let cases = [
        // Same-line block comment followed by same-line `//` comment before closing brace.
        "machine f() -> u64 {\n    1u64 /* block */ // line\n}\n",
        // Two same-line block comments followed by same-line `//` comment.
        "machine f() -> u64 {\n    1u64 /* first */ /* second */ // line\n}\n",
        // Same-line block comment followed by a next-line leading comment.
        "machine f() -> u64 {\n    1u64 /* block */\n    // leading\n}\n",
        // Same-line block comment followed by a blank line and leading comment.
        "machine f() -> u64 {\n    let x: u64 = 1u64; /* block */\n\n    // leading\n    x\n}\n",
        // End-of-file same-line block comment followed by a trailing line comment on same line.
        "machine f() -> u64 { 1u64 } /* eof block */ // eof line\n",
        // End-of-file same-line block comment followed by a next-line EOF comment.
        "machine f() -> u64 { 1u64 } /* eof block */\n// eof line\n",
    ];
    for input in cases {
        let formatted = format_text(input).unwrap_or_else(|error| {
            panic!("format_text failed on {input:?}: {error}");
        });
        assert_eq!(
            format_text(&formatted).expect("re-format must be idempotent"),
            formatted,
            "formatter not idempotent on {input:?}"
        );
    }
}

#[test]
fn formats_erased_data_and_value_indexed_domain() {
    let input = "\
data Region<AddressSpace, Access, Fill, base: address, length: u64> [linear, erased] {}

domain<AddressSpace, Access, Fill, base: address, length: u64> Region<AddressSpace, Access, Fill, base, length>::Backed;
";
    let formatted = format_text(input).expect("format erased data and value-indexed domain");
    assert!(
        formatted.contains("> [linear, erased]"),
        "expected space before `[linear, erased]` attribute, got:\n{formatted}"
    );
    assert_eq!(
        format_text(&formatted).expect("re-format must be idempotent"),
        formatted
    );
}

#[track_caller]
fn assert_formats_to(input: &str, expected: &str) {
    let formatted = format_text(input).expect("format array literal");
    assert_eq!(formatted, expected);
    assert_eq!(format_text(&formatted).expect("re-format"), expected);
}

#[test]
fn packs_wide_scalar_literal_arrays_within_max_width() {
    let cases = [
        // sixty-four bytes
        (
            "machine main() {\n    let values: Values = [48u8, 49u8, 50u8, 51u8, 52u8, 53u8, 54u8, 55u8, 56u8, 57u8, 97u8, 98u8, 99u8, 100u8, 101u8, 102u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];\n}\n",
            "machine main() {\n    let values: Values = [\n        48u8, 49u8, 50u8, 51u8, 52u8, 53u8, 54u8, 55u8, 56u8, 57u8, 97u8, 98u8, 99u8, 100u8, 101u8, 102u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,\n        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,\n        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8\n    ];\n}\n",
        ),
        // comma ends exactly at the limit
        (
            "machine main() {\n    let values: Values = [10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 1000u16, 1u8];\n}\n",
            "machine main() {\n    let values: Values = [\n        10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 1000u16,\n        1u8\n    ];\n}\n",
        ),
        // comma would pass the limit
        (
            "machine main() {\n    let values: Values = [10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10000u16, 1u8];\n}\n",
            "machine main() {\n    let values: Values = [\n        10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8,\n        10000u16, 1u8\n    ];\n}\n",
        ),
        // final item needs no comma
        (
            "machine main() {\n    let values: Values = [10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10000u16];\n}\n",
            "machine main() {\n    let values: Values = [\n        10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10000u16\n    ];\n}\n",
        ),
    ];
    for (input, expected) in cases {
        assert_formats_to(input, expected);
    }
}

#[test]
fn packs_negative_float_radix_and_boolean_literals_without_trailing_comma() {
    let cases = [
        // negative with trailing comma
        (
            "machine main() {\n    let values: Values = [-1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32];\n}\n",
            "machine main() {\n    let values: Values = [\n        -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32, -1i32\n    ];\n}\n",
        ),
        // mixed literals
        (
            "machine main() {\n    let values: Values = [-1i32, 0x1b, 1.5, -2.5, true, false, -1i32, 0x1b, 1.5, -2.5, true, false, -1i32, 0x1b, 1.5, -2.5, true, false];\n}\n",
            "machine main() {\n    let values: Values = [\n        -1i32, 0x1b, 1.5, -2.5, true, false, -1i32, 0x1b, 1.5, -2.5, true, false, -1i32, 0x1b, 1.5, -2.5, true, false\n    ];\n}\n",
        ),
    ];
    for (input, expected) in cases {
        assert_formats_to(input, expected);
    }
}

#[test]
fn keeps_non_scalar_or_commented_arrays_vertical_and_short_arrays_inline() {
    let cases = [
        // comment
        (
            "machine main() {\n    let values: Values = [\n10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, // last byte\n 0u8];\n}\n",
            "machine main() {\n    let values: Values = [\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8, // last byte\n        0u8\n    ];\n}\n",
        ),
        // identifier
        (
            "machine main() {\n    let values: Values = [10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, terminator];\n}\n",
            "machine main() {\n    let values: Values = [\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        terminator\n    ];\n}\n",
        ),
        // negated identifier
        (
            "machine main() {\n    let values: Values = [10i32, 10i32, 10i32, 10i32, 10i32, 10i32, 10i32, 10i32, 10i32, 10i32, 10i32, 10i32, -offset];\n}\n",
            "machine main() {\n    let values: Values = [\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        10i32,\n        -offset\n    ];\n}\n",
        ),
        // expression
        (
            "machine main() {\n    let values: Values = [10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 10u8, 1u8 + 2u8];\n}\n",
            "machine main() {\n    let values: Values = [\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        10u8,\n        1u8 + 2u8\n    ];\n}\n",
        ),
        // struct literals
        (
            "machine main() {\n    let values: Values = [Pair { left: 1u64, right: 2u64 }, Pair { left: 1u64, right: 2u64 }, Pair { left: 1u64, right: 2u64 }];\n}\n",
            "machine main() {\n    let values: Values = [\n        Pair { left: 1u64, right: 2u64 },\n        Pair { left: 1u64, right: 2u64 },\n        Pair { left: 1u64, right: 2u64 }\n    ];\n}\n",
        ),
        // short
        (
            "machine main() {\n    let values: Values = [1u8, 2u8, 3u8];\n}\n",
            "machine main() {\n    let values: Values = [1u8, 2u8, 3u8];\n}\n",
        ),
    ];
    for (input, expected) in cases {
        assert_formats_to(input, expected);
    }
}

#[test]
fn formats_invoke_runtime_machine_calls_and_grouped_callees() {
    let input = "\
machine run(cb: Fn, ops: @Ops, r: u32) -> u32 {
    let a: u32 = invoke cb(r);
    let b: u32 = invoke ops.value(r);
    let c: u32 = invoke (open_reader(r))(0u32);
    let d: u32 = suspends? invoke cb(a);
    let e: u32 = invoke (invoke get_reader())(0u32);
    b
}
";
    let expected = "\
machine run(
    cb: Fn,
    ops: @Ops,
    r: u32
) -> u32 {
    let a: u32 = invoke cb(r);
    let b: u32 = invoke ops.value(r);
    let c: u32 = invoke (open_reader(r))(0u32);
    let d: u32 = suspends? invoke cb(a);
    let e: u32 = invoke (invoke get_reader())(0u32);
    b
}
";
    assert_formats_to(input, expected);
}

#[test]
fn formats_sources_under_build_and_target_without_mutating_the_original_inode() {
    let root = temp_dir_path("source_directories");
    let original = "machine f() -> bool8 { true }\n";
    let mut paths = Vec::new();
    for name in ["build", "target", ".agents", ".git"] {
        let directory = root.join(name);
        std::fs::create_dir_all(&directory).unwrap();
        let file = directory.join("source.omg");
        std::fs::write(&file, original).unwrap();
        if !name.starts_with('.') {
            paths.push(file);
        }
    }
    let snapshot = root.join("snapshot");
    std::fs::hard_link(&paths[0], &snapshot).unwrap();
    let check = format_paths(std::slice::from_ref(&root), true).unwrap();
    assert_eq!(check.changed_files, paths);
    assert_eq!(std::fs::read_to_string(&paths[0]).unwrap(), original);
    let applied = format_paths(std::slice::from_ref(&root), false).unwrap();
    assert_eq!(applied.changed_files, paths);
    assert_eq!(std::fs::read_to_string(snapshot).unwrap(), original);
    for file in paths {
        assert_eq!(
            std::fs::read_to_string(file).unwrap(),
            format_text(original).unwrap()
        );
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn formats_verbatim_and_implicit_return_assembly_machines() {
    let input = "\
public asm machine padded_increment(value: u32) -> u32 verbatim registers eax = value {
    nop;
    add eax, 1;
}

asm machine drain(count: u32) registers ecx = count {
    transition -> done;
    asm machine done requires ecx == 0 {
    }
}
";
    let expected = "\
public asm machine padded_increment(
    value: u32
) -> u32
    verbatim
    registers eax = value
{
    nop;
    add eax, 1;
}

asm machine drain(
    count: u32
)
    registers ecx = count
{
    transition -> done;

    asm machine done
        requires ecx == 0
    {
    }
}
";
    assert_formats_to(input, expected);
}

#[test]
fn trims_trailing_horizontal_whitespace_in_line_comments_without_mismatch() {
    let input = "// lead  \t\nmachine f() { // after brace   \n    // note \n    let x: u8 = 1; // trailing\t \r\n}\n// eof   \n";
    let expected = "// lead\nmachine f() { // after brace\n    // note\n    let x: u8 = 1; // trailing\n}\n// eof\n";
    assert_formats_to(input, expected);

    // Block comments preserve their internal whitespace untouched.
    let block_input = "machine f() {\n    let x: u8 = /* keep   spaces */ 1;\n}\n";
    assert_formats_to(block_input, block_input);
}

#[test]
fn preserves_singleton_positional_pattern_comma_in_bindings_and_contract_matches() {
    let binding_input = "machine f(p: P, pair: Pair) -> u8 {\n    let (x,) = p;\n    let (a, b,) = pair;\n    let z: u8 = (x);\n    let sum: u8 = add(a, b,);\n    z + sum\n}\n";
    let binding_expected = "machine f(\n    p: P,\n    pair: Pair\n) -> u8 {\n    let (x,) = p;\n    let (a, b) = pair;\n    let z: u8 = (x);\n    let sum: u8 = add(a, b);\n    z + sum\n}\n";
    assert_formats_to(binding_input, binding_expected);

    let binding_before = source_syntax::parse_text(binding_input).expect("binding input parses");
    let binding_after =
        source_syntax::parse_text(binding_expected).expect("formatted binding parses");
    let binding_before_debug = normalize_syntax_debug(format!("{:?}", binding_before.syntax));
    let binding_after_debug = normalize_syntax_debug(format!("{:?}", binding_after.syntax));
    assert!(
        binding_after_debug.contains("role: RecordPattern")
            && binding_after_debug.contains("selector: Position(0)")
            && binding_after_debug.contains("selector: Position(1)"),
        "expected positional record patterns in binding AST"
    );
    assert_eq!(
        binding_before_debug, binding_after_debug,
        "formatting must preserve positional binding pattern structure"
    );

    let contract_input = "machine f(p: P) ensures match p { (x,) -> x } { }\n";
    let contract_expected = "\
machine f(
    p: P
)
    ensures match p { (x,) -> x }
{
}
";
    assert_formats_to(contract_input, contract_expected);

    let contract_before = source_syntax::parse_text(contract_input).expect("contract input parses");
    let contract_after =
        source_syntax::parse_text(contract_expected).expect("formatted contract parses");
    let contract_before_debug = normalize_syntax_debug(format!("{:?}", contract_before.syntax));
    let contract_after_debug = normalize_syntax_debug(format!("{:?}", contract_after.syntax));
    assert!(
        contract_after_debug.contains("Destructure(TableDestructurePattern")
            && contract_after_debug.contains("selector: Position(0)"),
        "expected positional destructure pattern in ensures match arm"
    );
    assert_eq!(
        contract_before_debug, contract_after_debug,
        "formatting must preserve contract match pattern structure"
    );

    // Multiline singleton positional pattern with internal comment also keeps its comma.
    let multiline_pattern_input = "machine f(\n    p: P\n) -> u8 {\n    let (\n        // field\n        x,\n    ) = p;\n    x\n}\n";
    assert_formats_to(multiline_pattern_input, multiline_pattern_input);
}

#[test]
fn formats_block_comments_at_block_boundaries_idempotently_on_first_pass() {
    let before_first_stmt = "machine f() {/* c */ x = 1;}\n";
    let before_first_stmt_expected = "\
machine f() {
    /* c */
    x = 1;
}
";
    assert_formats_to(before_first_stmt, before_first_stmt_expected);

    let before_close_brace = "machine f() { x = 1; /* c */ }\n";
    let before_close_brace_expected = "\
machine f() {
    x = 1;
    /* c */
}
";
    assert_formats_to(before_close_brace, before_close_brace_expected);

    let between_statements = "machine f() { x = 1; /* c */ y = 2; }\n";
    let between_statements_expected = "\
machine f() {
    x = 1;
    /* c */
    y = 2;
}
";
    assert_formats_to(between_statements, between_statements_expected);

    let empty_body_comment = "machine f() { /* c */ }\n";
    let empty_body_comment_expected = "\
machine f() {
    /* c */
}
";
    assert_formats_to(empty_body_comment, empty_body_comment_expected);
}

#[test]
fn formats_unified_membership_qualified_types_and_slice_ranges_idempotently() {
    let input = "\
machine check<T>(enabled: bool8, value: u64, limit: u64, items: @[u8])
requires enabled && value in D::<T>, (enabled && true) in D::<8>
requires value in D::<8> & E::<T> && !(value in F::<T>)
requires T == u64 in D<8> && value in D::<8> || u64 in D<8> == T
ensures value >= 0 && value < 10
terminates by value
{
    let cmp: bool8 = value in D < 8 && limit > 0;
    let a: @[u8] = @items[1..3];
    let b: @[u8] = @items[1..=3];
    let c: @[u8] = @items[1..];
    let d: @[u8] = @items[..3];
    let e: @[u8] = @items[..];
}
";
    let once = format_text(input).expect("first format pass should succeed");
    let twice = format_text(&once).expect("second format pass should succeed");
    assert_eq!(once, twice, "formatting twice must be idempotent");
    assert!(twice.contains("enabled && value in D::<T>"), "{twice}");
    assert!(twice.contains("(enabled && true) in D::<8>"), "{twice}");
    assert!(
        twice.contains("value in D::<8> & E::<T> && !(value in F::<T>)"),
        "{twice}"
    );
    assert!(
        twice.contains("T == u64 in D<8> && value in D::<8> || u64 in D<8> == T"),
        "{twice}"
    );
    assert!(twice.contains("value in D < 8 && limit > 0"), "{twice}");
    assert!(twice.contains("@items[1..3]"), "{twice}");
    assert!(twice.contains("@items[1..=3]"), "{twice}");
    assert!(twice.contains("@items[1..]"), "{twice}");
    assert!(twice.contains("@items[..3]"), "{twice}");
    assert!(twice.contains("@items[..]"), "{twice}");

    let parsed_before = source_syntax::parse_text(input).expect("input should parse");
    let parsed_after = source_syntax::parse_text(&twice).expect("formatted output should parse");
    assert_eq!(
        normalize_syntax_debug(format!("{:?}", parsed_before.syntax)),
        normalize_syntax_debug(format!("{:?}", parsed_after.syntax)),
        "formatting twice must preserve membership, qualified type, and comparison AST bindings"
    );
}

#[test]
fn formats_transparent_machine_equations_idempotently() {
    let input = r#"public machine square(value: u8) -> u16 = (value as u16) * (value as u16);
machine get(bytes: @[u8], index: u64) -> u8 requires index < bytes.length = bytes[index];
machine add_nat(left: Nat, right: Nat) -> Nat = match left { Nat::Zero -> right, Nat::Successor { previous } -> Nat::Successor { previous: add_nat(previous, right) } };
boundary machine family_axiom<A: |proof|::Type<0>, F: A -> |proof|::Type<0>>(x: A) -> F(x);
"#;
    let once = format_text(input).expect("format machine equations");
    let twice = format_text(&once).expect("reformat machine equations");
    assert_eq!(
        once, twice,
        "machine equation formatting must be idempotent"
    );
    let parsed_before = source_syntax::parse_text(input).expect("input equations should parse");
    let parsed_after = source_syntax::parse_text(&twice).expect("formatted equations should parse");
    assert_eq!(
        normalize_syntax_debug(format!("{:?}", parsed_before.syntax)),
        normalize_syntax_debug(format!("{:?}", parsed_after.syntax)),
        "formatting machine equations must preserve AST structure"
    );
}

fn normalize_syntax_debug(debug: String) -> String {
    let mut normalized = String::with_capacity(debug.len());
    let bytes = debug.as_bytes();
    let mut index = 0usize;
    while index < bytes.len() {
        if debug[index..].starts_with("Span { start: ")
            || debug[index..].starts_with("CompactSourceSpan { start: ")
        {
            let brace_end = debug[index..].find('}').map(|offset| index + offset + 1);
            if let Some(end) = brace_end {
                normalized.push_str("Span { .. }");
                index = end;
                continue;
            }
        }
        if debug[index..].starts_with("generation: ") {
            normalized.push_str("generation: _");
            index += "generation: ".len();
            while index < bytes.len() && bytes[index].is_ascii_digit() {
                index += 1;
            }
            continue;
        }
        let ch = debug[index..].chars().next().unwrap();
        normalized.push(ch);
        index += ch.len_utf8();
    }
    normalized
}
