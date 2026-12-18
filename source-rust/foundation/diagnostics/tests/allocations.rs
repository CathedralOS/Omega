//! Isolate the diagnostic buffers from source storage and proof search.
use diagnostics::{DiagnosticStage, join_messages, located_message, write_diagnostics};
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
    let path = Path::new("α.omg");
    let position = SourcePosition {
        line: usize::MAX,
        column: 0,
    };
    let message = "長".repeat(512);
    let before = BYTES.get();
    let rendered = located_message(path, position, &message);
    assert_eq!(BYTES.get() - before, rendered.len());
    assert_eq!(rendered, format!("α.omg:{}:0: {message}", usize::MAX));
}
