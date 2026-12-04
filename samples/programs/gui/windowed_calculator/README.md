# Windowed calculator

A persistent software-rendered desktop calculator: a native window, per-frame
message pumping, keyboard input, a 64x64 software framebuffer stretched into
the client area, calculator state with memory recall, and explicit
state-machine dispatch for every interaction. Digits, `+ - * /`, Enter or
`=`, Backspace, `C`, `S` (sign), `M` (memory add), `R` (memory recall);
Escape or closing the window exits. The header documents no exit oracle:
the application waits for user input.

From the repository root with the development `omega` CLI:

```sh
omega packages update --project samples/gui/windowed_calculator --target macos_arm64 --offline
# If review is required, inspect the reported file and decide its pending rows.
omega packages update --resume --project samples/gui/windowed_calculator --offline
omega --build-dir build samples/gui/windowed_calculator/main.omg
```

Launch the published application on macOS with `open -n build/windowed_calculator.app`.

The GUI subsystem keeps the console surface to exit plus a status line.
Build selects explicit Windows and macOS providers backed by ordinary SDK
machines. The observations below cover macOS ARM64.

## Status (macOS ARM64, 2026-11-01)

Normal package review, source checking and native application publication pass
with the calculator's scalar predicates restored. The SDK uses whole-array
string contracts and Build-owned native bindings; its window helpers are
ordinary machines, with target selection retained in Build. Framebuffer
presentation copies the complete shared pixel view into native-owned image
storage. The offscreen native regression checks all pixel bytes after the
original storage is overwritten and its activation ends, alongside the C
calling convention and neighboring canaries.

The Terminal comparison refuses at runtime admission. The AppKit and
Objective-C requirements reach core services (`NativeImageLoad`,
`ForeignCodeExecution`, `WindowManagement` and others), and the private native sponsor performs only
reach declared by the import's own package. This is an unavailable
comparison, not an observed program exit. The last observed refusal predates
that package-local rule; macOS has not been re-run since. Their declared
ceilings remain intact.

The application has no exit oracle, so the sample gate builds it without
launching it (`no-oracle`). Rendering, keyboard input and normal close require
observation in a desktop session; a successful build does not establish them.
