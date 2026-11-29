//! A caller can rely on the byte it observed until a write reaches that slice.
use super::program;

const SOURCE: &str = r#"machine take(view: @[u8], i: u64) -> u8
requires i < view.length
requires view[i] == 47u8
{ view[i] }
machine replace(view: @mutable [u8], i: u64)
requires i < view.length
{ view[i] = 0u8; }
machine guarded(view: @mutable [u8], i: u64) -> u8
requires i < view.length {
    match view[i] == 47u8 {
        true -> take(view, i),
        false -> 0u8,
    }
}
machine main() crashes Trap {
    let mutable data: [u8; 3] = [23u8, 47u8, 0u8];
    match guarded(@mutable data[..], 1u64) == 47u8 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;

#[test]
fn a_guarded_slice_element_meets_the_callee_requirement() {
    for carrier in ["u8", "u32"] {
        program::assert_silent_return(&SOURCE.replace("u8", carrier));
    }
}

#[test]
fn a_call_that_overwrites_the_byte_retires_the_guard() {
    let changed = SOURCE.replace(
        "true -> take(view, i)",
        "true -> { replace(view, i); take(view, i) }",
    );
    let (output, report) = program::invoke(&changed, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("call take from guarded") && report.contains("view[i] == 47"),
        "{report}"
    );
}

#[test]
fn a_guard_on_a_shared_subslice_reads_that_subslices_first_element() {
    let source = r"machine take(view: @[u32], i: u64) -> u32
requires i < view.length
requires view[i] == 47u32
{ view[i] }
machine guarded(left: @[u32]) -> u32
requires 1u64 < left.length {
    let tail: @[u32] = @left[1u64..];
    match 0u64 < tail.length && tail[0u64] == 47u32 {
        true -> take(tail, 0u64), false -> 0u32,
    }
}
machine main() crashes Trap {
    let a: [u32; 2] = [0u32, 47u32];
    let b: [u32; 2] = [47u32, 0u32];
    match guarded(@a[..]) == 47u32 && guarded(@b[..]) == 0u32 {
        true -> {}, false -> { crash Trap; },
    }
}";
    program::assert_silent_return(source);

    let shifted = source.replace("tail[0u64] == 47u32", "left[0u64] == 47u32");
    let (output, report) = program::invoke(&shifted, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("call take from guarded"), "{report}");
}
