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
fn formats_machine_with_vertical_params_clauses_and_hybrid_braces() {
    let input = "\
machine has_duplicate(entries: @[|types|::Import; 4], i: u64, contract: u64, prior: u64) -> bool requires i < 4u64 terminates by prior -> |nat|::Nat::IncreasingTo(4u64) {
    transition prior < i { true -> compare(entries, i, contract, prior), _ -> (false) }
}
";
    let expected = "\
machine has_duplicate(
    entries: @[|types|::Import; 4],
    i: u64,
    contract: u64,
    prior: u64
) -> bool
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
fn formats_zero_arg_and_single_arg_machines_according_to_rules() {
    let input = "\
machine asdf() {}
machine with_ret() -> bool { true }
machine with_ret_clause() -> bool reaches none { true }
machine mark_tile(context: @mutable |context|::UiContext) -> bool { context.changed = true; true }
";
    let expected = "\
machine asdf() {
}
machine with_ret(
) -> bool {
    true
}
machine with_ret_clause(
) -> bool
    reaches none
{
    true
}
machine mark_tile(
    context: @mutable |context|::UiContext
) -> bool {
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
use {system}/simd/i16x16.omg as i16x16;
use bar.omg as bar;
use a/b/c.omg as c; // trailing comment
use {system}/simd/i16x16.omg as simd16;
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
use {system}/simd/i16x16.omg;
use bar.omg;
use a/b/c.omg; // trailing comment
use {system}/simd/i16x16.omg as simd16;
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
fn check_mode_and_in_place_write_work_on_files_and_directories() {
    let dir = temp_dir_path("dir_test");
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let file = dir.join("sample.omg");
    std::fs::write(&file, "machine f() -> bool { true }\n").expect("write sample");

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
fn formats_all_omega_compiler_and_app_sources_idempotently() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["../../../source/subsystems", "../../../source/application"] {
        let dir = manifest_dir.join(rel);
        if dir.is_dir() {
            assert_dir_formats_idempotently(&dir, 1);
        }
    }
}

fn assert_dir_formats_idempotently(dir: &Path, min_files: usize) {
    let mut files = Vec::new();
    super::collect_omg_files(dir, &mut files).expect("collect .omg files");
    assert!(
        files.len() >= min_files,
        "expected at least {min_files} .omg files under {}, found {}",
        dir.display(),
        files.len()
    );

    for path in files {
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|err| panic!("read {}: {err}", path.display()));
        let first = format_text(&source)
            .unwrap_or_else(|err| panic!("format_text failed on {}: {err}", path.display()));
        let second = format_text(&first)
            .unwrap_or_else(|err| panic!("second format_text failed on {}: {err}", path.display()));
        if first != second {
            for (idx, (a, b)) in first.lines().zip(second.lines()).enumerate() {
                if a != b {
                    panic!(
                        "formatter is not idempotent on {} at line {}:\n  first:  {a:?}\n  second: {b:?}",
                        path.display(),
                        idx + 1
                    );
                }
            }
            panic!(
                "formatter is not idempotent on {} (line count {} vs {})",
                path.display(),
                first.lines().count(),
                second.lines().count()
            );
        }
    }
}
