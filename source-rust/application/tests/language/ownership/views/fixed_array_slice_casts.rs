//! The owner ruling on slices and fixed-array references: `as` converts
//! between `@[T; N]` and `@[T]` at the call site, and an expected argument
//! type alone performs no conversion. The slice covers all `N` elements of the
//! same backing, and its length comes from the array type. The other way,
//! `view as @[T; N]` needs a proof that the view holds exactly `N` elements,
//! and `@view[a..b] as @[T; N]` selects that window first; both borrow the
//! view's own storage.
//!
//! See `wiki/spec/layouts/recasts.md`, "Slices and fixed-array references".

#[path = "../../../support/observations.rs"]
mod observations;
use observations::project;

use platform_custody::temporary_directory::TemporaryDirectory;

const BUILD: &str = "use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"casts\" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
";

fn stage(name: &str, main: &str) -> TemporaryDirectory {
    project::stage(name, &[("build.omg", BUILD), ("main.omg", main)])
}

/// Each form of fixed-array reference reaches a slice formal through `as`,
/// and the slice reads the same elements.
#[test]
fn a_fixed_array_reference_casts_to_a_slice_of_its_whole_extent() {
    let main = "machine total(items: @[u8]) -> u64 requires items.length == 4 {
    (items[0] as u64) + (items[1] as u64) + (items[2] as u64) + (items[3] as u64)
}
machine via(lane: @[u8; 4]) -> u64 { total(lane as @[u8]) }
public machine main() crashes? Trap {
    let row: [u8; 4] = [1u8, 2u8, 3u8, 40u8];
    let borrowed: u64 = total(@row as @[u8]);
    let held: @[u8; 4] = @row;
    let local: u64 = total(held as @[u8]);
    let formal: u64 = via(@row);
    transition borrowed == 46u64 && local == 46u64 && formal == 46u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
";
    observations::assert_silent_return(|| stage("array-to-slice", main), &["build.omg"]);
}

/// Without the cast, a fixed-array reference does not become a slice.
#[test]
fn a_bare_fixed_array_reference_is_not_a_slice_argument() {
    let main = "machine first(items: @[u8]) -> u8 requires items.length > 0 { items[0] }
machine via(lane: @[u8; 4]) -> u8 { first(lane) }
public machine main() {
    let row: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    _ = via(@row);
}
";
    let scratch = stage("bare-array-argument", main);
    let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("TypeMismatch") && report.contains("main.omg:2:43"),
        "{report}"
    );
}

const VIEW_TO_ARRAY: &str =
    "machine total(lane: @[u8; 4]) -> u64 { (lane[0] as u64) + (lane[3] as u64) }
machine window(row: @[u8]) -> u64 requires row.length >= 6 {
    let lane: @[u8; 4] = @row[2..6] as @[u8; 4];
    total(lane)
}
machine whole(row: @[u8]) -> u64 requires row.length == 4 {
    let lane: @[u8; 4] = row as @[u8; 4];
    total(lane)
}
public machine main() crashes? Trap {
    let data: [u8; 6] = [1u8, 2u8, 3u8, 40u8, 5u8, 60u8];
    let w: u64 = window(@data as @[u8]);
    let a: [u8; 4] = [1u8, 2u8, 3u8, 40u8];
    let h: u64 = whole(@a as @[u8]);
    transition w == 63u64 && h == 41u64 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
";

/// A view, or a window of one, casts to a fixed-array reference that reads
/// the view's own elements, on Psi and in native code.
#[test]
fn a_view_casts_to_a_fixed_array_reference_of_its_proven_length() {
    observations::assert_silent_return(|| stage("view-to-array", VIEW_TO_ARRAY), &["build.omg"]);
}

/// The cast needs a proof that the view holds exactly `N` elements.
#[test]
fn a_view_without_a_length_proof_does_not_cast_to_a_fixed_array() {
    for (name, body) in [
        (
            "unproven-view",
            "let lane: @[u8; 4] = row as @[u8; 4]; total(lane)",
        ),
        (
            "short-window",
            "let lane: @[u8; 4] = @row[0..3] as @[u8; 4]; total(lane)",
        ),
    ] {
        let main = format!(
            "machine total(lane: @[u8; 4]) -> u64 {{ (lane[0] as u64) + (lane[3] as u64) }}
machine whole(row: @[u8]) -> u64 requires row.length >= 3 {{ {body} }}
public machine main() {{
    let a: [u8; 4] = [1u8, 2u8, 3u8, 40u8];
    _ = whole(@a as @[u8]);
}}
"
        );
        let scratch = stage(name, &main);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{name}: {report}");
        assert!(
            report.contains("cannot prove operation safety"),
            "{name}: {report}"
        );
    }
}

#[test]
fn dynamic_windows_update_only_the_selected_elements_and_require_exact_length() {
    let program = "machine write_window(pixels: @mutable [u8], offset: u64)
requires pixels.length >= 6u64 && offset <= 4u64
{
    let lane: @mutable [u8; 2] = @mutable pixels[offset..(offset + 2u64)] as @mutable [u8; 2];
    lane[1] = 8u8;
}
public machine main() crashes? Trap {
    mutable pixels: [u8; 6] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8];
    write_window(@mutable pixels[..], 3u64);
    transition pixels[0] == 1u8 && pixels[3] == 4u8 && pixels[4] == 8u8 && pixels[5] == 6u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
";
    let shared = program.replace("@mutable pixels[offset", "@pixels[offset");
    let different = program
        .replace("[u8; 2]", "[u16; 2]")
        .replace("lane[1] = 8u8", "lane[1] = 8u16");
    for invalid in [shared, different] {
        let scratch = stage("incompatible-window", &invalid);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(
            !output.status.success()
                && report.contains("preserve the view's element type and access"),
            "{report}"
        );
    }
    for element in ["u8", "u16"] {
        let typed = program.replace("u8", element);
        observations::assert_silent_return(|| stage("dynamic-window", &typed), &["build.omg"]);
        for length in ["1u64", "3u64"] {
            let wrong = typed
                .replace("offset + 2u64", &format!("offset + {length}"))
                .replace("offset <= 4u64", "offset <= 3u64");
            let scratch = stage("wrong-window-length", &wrong);
            let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
            assert!(
                !output.status.success() && report.contains("cannot prove operation safety"),
                "{element} {length} {report}"
            );
        }
    }
}

const MUTABLE_WINDOW: &str =
    "machine fill(lane: @mutable [u8; 4]) { lane[0] = 9u8; lane[3] = 7u8; }
machine window(row: @mutable [u8]) requires row.length >= 6 {
    let lane: @mutable [u8; 4] = @mutable row[2..6] as @mutable [u8; 4];
    fill(lane);
}
machine direct(row: @mutable [u8]) requires row.length >= 2 {
    let lane: @mutable [u8; 2] = @mutable row[0..2] as @mutable [u8; 2];
    lane[1] = 8u8;
}
public machine main() crashes? Trap {
    mutable data: [u8; 6] = [1u8, 2u8, 3u8, 40u8, 5u8, 60u8];
    window(@mutable data[..]);
    direct(@mutable data[..]);
    transition data[0] == 1u8 && data[1] == 8u8 && data[2] == 9u8 && data[3] == 40u8
        && data[4] == 5u8 && data[5] == 7u8 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
";

/// A window of a mutable view casts to a mutable fixed-array reference, and
/// writes through it land in the view's backing, on Psi and in native code.
#[test]
fn a_mutable_window_casts_to_a_mutable_fixed_array_reference() {
    observations::assert_silent_return(|| stage("mutable-window", MUTABLE_WINDOW), &["build.omg"]);
}

/// The mutable reference is an exclusive loan of its window, and a shared
/// view cannot lend mutable access.
#[test]
fn a_mutable_fixed_array_reference_keeps_its_window_exclusive() {
    for (name, body, expected) in [
        (
            "write-around-reference",
            "let lane: @mutable [u8; 4] = @mutable row[2..6] as @mutable [u8; 4]; row[2] = 1u8; lane[0] = 9u8;",
            "conflicting loans",
        ),
        (
            "short-mutable-window",
            "let lane: @mutable [u8; 4] = @mutable row[0..3] as @mutable [u8; 4]; lane[0] = 9u8;",
            "cannot prove operation safety",
        ),
    ] {
        let main = format!(
            "machine window(row: @mutable [u8]) requires row.length >= 6 {{ {body} }}
public machine main() {{
    mutable data: [u8; 6] = [1u8, 2u8, 3u8, 40u8, 5u8, 60u8];
    window(@mutable data[..]);
}}
"
        );
        let scratch = stage(name, &main);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{name}: {report}");
        assert!(report.contains(expected), "{name}: {report}");
    }
    let main = "machine window(row: @[u8]) requires row.length >= 6 {
    let lane: @mutable [u8; 4] = @mutable row[2..6] as @mutable [u8; 4];
    lane[0] = 9u8;
}
public machine main() {
    let data: [u8; 6] = [1u8, 2u8, 3u8, 40u8, 5u8, 60u8];
    window(@data[..]);
}
";
    let scratch = stage("shared-view-mutable-window", main);
    let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
    assert!(!output.status.success(), "{report}");
}

const CAPTURED_WINDOW: &str =
    include_str!("../../../fixtures/ownership/run/captured_array_window/main.omg");

#[test]
fn fixed_array_reads_start_at_the_captured_offset_in_an_inline_field() {
    observations::assert_silent_return(
        || stage("inline-array-window", CAPTURED_WINDOW),
        &["build.omg"],
    );
}

#[test]
fn a_captured_array_window_requires_its_extent_and_keeps_its_loan() {
    for (name, source, expected) in [
        (
            "short-inline-window",
            CAPTURED_WINDOW.replace("off + 2]", "off + 1]"),
            "cannot prove operation safety",
        ),
        (
            "conflicting-inline-write",
            CAPTURED_WINDOW.replace("    bytes[1]", "    main.buf[off] = 77;\n    bytes[1]"),
            "storage is changed while a conflicting reference remains live",
        ),
    ] {
        let scratch = stage(name, &source);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{name}: {report}");
        assert!(report.contains(expected), "{name}: {report}");
    }
}

const SCALED_WINDOW: &str =
    include_str!("../../../fixtures/representation_recast/run/scaled_window/main.omg");

/// The cast measures the two-word window handed to the callee. Reading the
/// first and last bytes of each word also checks the offset into the backing.
#[test]
fn a_shared_slice_recast_uses_the_captured_offset_and_converted_count() {
    for source in ["words", "@words[..]"] {
        let program = SCALED_WINDOW.replace("words as", &format!("{source} as"));
        observations::assert_silent_return(|| stage("scaled-window", &program), &["build.omg"]);
    }
}

#[test]
fn a_shared_slice_recast_requires_a_bound_on_the_converted_count() {
    let unbounded = SCALED_WINDOW.replace("requires words.length <= 2u64", "");
    let scratch = stage("unbounded-window", &unbounded);
    let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
    assert!(
        !output.status.success() && report.contains("cannot prove operation safety"),
        "{report}"
    );
}
