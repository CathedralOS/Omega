//! Isolate the diagnostic buffers from source storage and proof search.
use diagnostics::{
    Diagnostic, DiagnosticStage, ResolvedSourceLocation, join_messages, located_message,
    write_diagnostics,
};
use source_text::SourcePosition;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::path::Path;

thread_local! {
    static BYTES: Cell<usize> = const { Cell::new(0) };
}

struct CountingAllocator;

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

// SAFETY: Forward unchanged pointers and layouts to System. The thread-local
// counter needs no allocation, and default realloc goes through alloc.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        BYTES.set(BYTES.get().wrapping_add(layout.size()));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        unsafe { System.dealloc(pointer, layout) }
    }
}

#[test]
fn empty_stage_diagnostics_allocate_zero_bytes() {
    let before = BYTES.get();
    let diagnostics = DiagnosticStage::Checking.attribute(black_box(Vec::new()));
    let mut output = join_messages(&diagnostics);
    write_diagnostics(&mut output, &diagnostics).unwrap();
    black_box((&diagnostics, &output));
    assert_eq!(BYTES.get(), before);
    assert!(output.is_empty());
}

#[test]
fn located_errors_allocate_only_the_finished_message() {
    let position = SourcePosition {
        line: usize::MAX,
        column: 0,
    };
    let message = "長".repeat(512);
    for (path, expected_path) in [
        ("α.omg", "α.omg"),
        (r"\\?\C:\α.omg", r"C:\α.omg"),
        (r"\\?\UNC\server\share\α.omg", r"\\server\share\α.omg"),
    ] {
        let before = BYTES.get();
        let rendered = located_message(Path::new(path), position, &message);
        assert_eq!(BYTES.get() - before, rendered.len());
        assert_eq!(
            rendered,
            format!("{expected_path}:{}:0: {message}", usize::MAX)
        );
    }
}

#[test]
fn resolved_network_path_writes_into_existing_storage() {
    let mut diagnostic = Diagnostic::error("failure");
    diagnostic.resolved_location = Some(ResolvedSourceLocation {
        package: Some("app".into()),
        path: r"\\?\UNC\server\share\α.omg".into(),
        line: 12,
        column: 3,
    });
    let expected = "error: failure\n    in package `app`, \\\\server\\share\\α.omg:12:3";
    let mut output = String::with_capacity(expected.len());
    let before = BYTES.get();
    write_diagnostics(&mut output, &[diagnostic]).unwrap();
    assert_eq!(BYTES.get(), before);
    assert_eq!(output, expected);
}
