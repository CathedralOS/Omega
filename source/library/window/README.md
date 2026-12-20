# Windowing

Add the bundled `window` dependency in [build.omg](../../../source-rust/application/tests/fixtures/linux_window/run/portable/build.omg), then import `{window}/window.omg`. The [portable client](../../../source-rust/application/tests/fixtures/linux_window/run/portable/main.omg) uses the same four operations on all six hosted targets. The package selects Win32 on Windows, AppKit on macOS and the following policy on Linux:

1. Try the Wayland socket named by `WAYLAND_DISPLAY` (default `wayland-0`, relative to `XDG_RUNTIME_DIR` unless absolute). Establish a surface with the compositor, shared-memory and xdg-shell interfaces.
2. If setup fails, close the partial connection and try X11 via `DISPLAY`. Resolve the Xlib functions once at open, keeping the library loaded until close. An automatic client has no startup dependency on Xlib or libwayland.
3. If neither is available, `open` returns false. Once open, the window never changes providers.

To require a particular backend, select it in the application Build. A pinned backend never falls back.

```omega
use {window}/window.omg as api;
use {window}/platforms/linux/wayland/wayland.omg as wayland;

// In build, after adding the dependency:
Build::select_provider::<|api|::WindowHost, |wayland|::WaylandWindowHost>(builder, linux_x86_64);
```

For X11 use `X11WindowHost` from `{window}/platforms/linux/linux.omg`. Select separately for `linux_arm64` when shipping both.

## Software windows

- Start with zero-initialized `Window` storage. Open on the UI thread with dimensions from 1 to 8192 on each axis. Treat the fields as provider state: do not edit them, duplicate the handles or transfer them to another thread.
- Use `poll` to process native messages without waiting. A true result supplies an event. False means no portable event was delivered; continue pumping on subsequent ticks. Handle `REDRAW`, `CLOSE_REQUESTED` and `DISCONNECTED`. A `RESIZED` notification reports a suggested size; it does not reallocate the fixed-size pixel surface. This is a minimal presentation API, not a keyboard, pointer or widget toolkit.
- Pass exactly width × height top-down `u32` pixel words to `present`. Use opaque pixels (`0xFFRRGGBB`). The call borrows your pixels only until it returns. Success means submitted, not displayed. On Wayland, each submission writes into one of two shared buffers. If both are busy, `present` returns false; pump events to process compositor releases before retrying. On X11 the default visual must be depth 24.
- Call `close` once for each successful open, including after disconnect. The Win32 message pump dispatches thread messages; use a single window on that UI thread. For native control use the [Win32](../system/window/platforms/windows/gui_host.omg) or [AppKit](../system/window/platforms/darwin/gui.omg) APIs in `system`.

## Direct X11 and XWayland

On Linux, `Xlib::open_display(0)` connects to the default X display and returns zero if unavailable. Keep the connection and its `protocols` on the owning thread. Use `create_window` for each top-level, set its title, then map it. Wait with `next_event`, or call `pending` before taking an event when doing other work. Reuse one `Event`; check the window ID and event type before interpreting it. A close request is advisory. Destroy each live window once and close the display last. See the [native example](../../../source-rust/application/tests/fixtures/linux_window/run/x11/main.omg). This backend needs `libX11.so.6` and an X server, not a native Wayland connection.

For [software presentation](platforms/linux/surface.omg), keep the default surface alongside the display. Pass your own native 32-bit pixel words, row width in pixels, height and damaged rectangle to `present`. It supports the default depth-24 visual. Flush once after submitting the batch. The wrapper allocates no framebuffer and does not wait for completion; Xlib can still copy or convert data for transport.
