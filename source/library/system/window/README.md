# Windowing

Add the bundled `system` dependency in [build.omg](../../../../source-rust/application/tests/fixtures/linux_window/run/portable/build.omg), then import `{system}/window/window.omg`. The [portable client](../../../../source-rust/application/tests/fixtures/linux_window/run/portable/main.omg) uses the same window operations on all six hosted targets. The portable API selects Win32 on Windows, AppKit on macOS and the following policy on Linux:

1. Try the Wayland socket named by `WAYLAND_DISPLAY` (default `wayland-0`, relative to `XDG_RUNTIME_DIR` unless absolute). Establish a surface with the compositor, shared-memory and xdg-shell interfaces.
2. If setup fails, close the partial connection and try X11 via `DISPLAY`. Resolve the Xlib functions once at open, keeping the library loaded until close. An automatic client has no startup dependency on Xlib or libwayland.
3. If neither is available, `open` returns false. Once open, the window never changes providers.

To require a particular backend, select it in the application Build. A pinned backend never falls back.

```omega
use {system}/window/window.omg as api;
use {system}/window/platforms/linux/wayland/wayland.omg as wayland;

// In build, after adding the dependency:
Build::select_provider::<|api|::WindowHost, |wayland|::WaylandWindowHost>(builder, linux_x86_64);
```

For X11 use `X11WindowHost` from `{system}/window/platforms/linux/linux.omg`. Select separately for `linux_arm64` when shipping both.

## Software windows

Use `WindowHost::open_hidden(@mutable window, "Title", bounds)` to prepare
a titled window before revealing it. `WindowBounds` carries the initial
client width and height in pixels and a preferred left and top position.
AppKit centers the window. On Wayland the compositor chooses placement.
The title must be UTF-8 without embedded NUL bytes, at most 4083 bytes
so it fits in one Wayland request. The host copies it during the call.

On Linux and macOS, set `window.minimum_width` and `window.minimum_height` before
`open` or `open_hidden` to request a minimum client size. Each defaults
to zero (unrestricted) and cannot exceed the corresponding initial size.
Wayland sends the request before the initial surface commit. X11 sets
`WM_NORMAL_HINTS` before mapping. AppKit applies the minimum in points to the
[content view](https://developer.apple.com/documentation/appkit/nswindow/contentminsize)
before showing the window. With both fields zero it keeps the system defaults.
The desktop can override size hints.
Use the reported client size for layout even when it is smaller. The
hints persist on reuse and do not constrain the submitted pixel buffer.
Win32 does not send these hints.

### Client-drawn title bars

Set `window.client_frame = true` before `WindowHost::open_hidden` to draw
the title and controls in the client. Keep passing the title for the
task switcher. The default keeps the native frame where available.
X11 window managers can ignore the decoration hint.

After showing the window, use `WindowControls::request(@mutable window, action)`.
The return value reports whether the platform accepted the request. Use
resize events for actual client dimensions. Requests on hidden or closed
windows return false.

- Send `WindowAction::Minimize` or `WindowAction::ToggleMaximize` when a
  button activates. Close through the application's normal shutdown path.
- Send `WindowAction::Move` during a left-button gesture in the title bar.
  Win32 and Linux allow waiting for the first drag motion. AppKit requires
  the original button-down event and uses the standard zoom action for
  maximize.
- For a sizing border, send the matching action, such as
  `WindowAction::ResizeBottomRight`, on the initial press. Win32 client
  frames deliver resize events throughout a captured drag. Keep polling and
  repaint on resize. Escape restores the starting bounds. AppKit keeps its
  native edge handling and declines explicit resize requests.
- End the application gesture at handoff. Native window management may
  consume the release. Win32 can dispatch messages before the call returns.

To change the pointer over the client, call
`PointerCursor::set(@mutable window, Cursor::Text)` when handling pointer
motion, including motion during a drag. Request `Cursor::Default` for
ordinary client space. The window system can reset the cursor between
events, so repeat the request even if the shape did not change. A false
result means the host could not apply the request. No cursor handle
transfers to the caller.

The shapes are `Default`, `Text`, `Pointer`, `Grab`, `Grabbing`, `Move`,
`NoDrop`, `ResizeHorizontal`, `ResizeVertical`, `ResizeNorthWestSouthEast`
and `ResizeNorthEastSouthWest`. Shapes are hints.
For example, Win32 uses its hand for Grab and its move cursor for
Grabbing. X11 uses core cursor glyphs and inherits the parent cursor
for Default. AppKit uses the closed hand for Move.

Wayland needs `wp_cursor_shape_manager_v1` and a current pointer enter
event. The provider binds one cursor device on first use and resends
the shape after each enter. Older compositors keep their own cursor.
A successful request does not wait for a compositor acknowledgement.

On X11, use `x11_default` from [linux.omg](platforms/linux/linux.omg)
to read a resource from the current display. For example, pass `"Xft\0"`
and `"dpi\0"`. Leave room in the output for a trailing zero. The returned
length excludes it and is zero for missing, empty or oversized values.
For desktop settings, call `linux::x11_settings` with the open window and
a mutable byte slice. It returns the length of the complete
[XSettings property](https://specifications.freedesktop.org/xsettings/latest/)
for that screen. Pass only those bytes and a case-sensitive name to
`xsettings::integer` from [xsettings.omg](platforms/linux/xsettings.omg).
The result distinguishes zero from a missing or malformed setting.
Applications choose their own units and fallback policy.

For monitor geometry, pass a root position from `linux::x11_pointer_position`
or a point in root pixels to `linux::x11_monitor`. It returns the active
monitor at that point, falling back to the first active monitor. The
rectangle is in pixels and the physical size is in millimeters. Width zero
means no monitor was found. An output may report zero physical dimensions.
The first query loads `libXrandr.so.2` if available and requires RandR 1.2
or newer. Closing the display releases the library.

Use `linux::x11_client_monitor` to locate a mapped window independently
of the pointer. It translates the client origin into root coordinates
and selects the active monitor with the largest overlap in pixels.
Ties, including a fully offscreen client, favor the first active monitor
among the tied outputs. An unavailable translation returns zero width.

The X11 backend opens `libX11-xcb.so.1` when available. It sends a
checked property request on the existing X connection so a disappearing
settings owner can fail without closing the application. A missing bridge
or manager, a short buffer or a non-X11 window gives a zero length.
The read is a snapshot. It does not subscribe to future changes.

Before showing the window, `x11_resize_hidden` can revise the client and
minimum sizes in pixels. After mapping, `x11_request_resize` sets the
minimum size hints and asks the window manager for a new client size.
A successful request leaves the reported client size intact until
`ConfigureNotify` arrives. Both operations leave the drawing buffer unchanged.

For an event loop with a deadline, `linux::x11_wait_for` takes a
nonnegative timeout in milliseconds. It returns true for queued input,
connection activity or timeout, without consuming an event. Poll the
window to distinguish events from a timeout. A failed wait or a non-X11
window returns false.

Call `WindowHost::show(@mutable window)` once the initial layout is ready.
It is safe to call again. Submit the first frame after showing the window.
On Wayland the first buffer maps the surface. A premature submission
there returns false. Close the window even if setup fails after opening.

Use `window.client_width` and `window.client_height` for layout after opening
and after each `RESIZED` event. These values use the same coordinates as
pointer events, including AppKit points and Wayland surface units. On Wayland
a zero size hint keeps the current value for that axis. The client size
changes when the surface configuration is acknowledged. Closing clears it.

The dimensions of the last pixel buffer remain in `window.width` and
`window.height`. Resizing that buffer does not resize the native client.

For sharper rendering on Wayland, read `preferred_buffer_scale(@window)`
at open and on `REDRAW`. Multiply each client dimension by that integer
when allocating the pixel buffer and call
`set_buffer_scale(@mutable window, scale)` before presenting it. Choose
a smaller scale if either dimension would exceed 8192 pixels. Both pixel
dimensions must be divisible by the chosen scale. The request persists
across frames and takes effect with the next submitted buffer. Pointer
coordinates and client dimensions stay in surface units.

The default buffer scale is one. Version 6 surfaces report the compositor's
preference directly. Versions 3 through 5 use the first bound output's
scale while the surface intersects it. Older surfaces and other hosts
support only scale one.


`window.display_size` is independent of the client area and pixel buffer. On
Windows and macOS it reports the primary display at open. On X11 it reports
the default screen, which can span monitors. Wayland has no primary output:
poll to receive the first advertised output's current mode in pixels, not
scaled surface coordinates. Zero dimensions mean unavailable, including
before a mode arrives, after output removal and after close.

- Start with zero-initialized `Window` storage. Open on the UI thread with dimensions from 1 to 8192 on each axis. Treat the fields as provider state: do not edit them, duplicate the handles or transfer them to another thread.
- Use `poll` to process native messages without waiting. A true result supplies an event. False means no portable event was delivered; continue pumping on subsequent ticks. Handle `REDRAW`, `CLOSE_REQUESTED` and `DISCONNECTED`. A `RESIZED` notification reports a suggested size; the pixel surface retains its previous size. Keyboard and pointer input use this same event stream.
- After draining work, call `blocks? WindowHost::wait(@window)` on the UI thread to sleep until there is activity. Waiting leaves the next event in the queue. It returns false for a closed window or a failed wait. Call `poll` again on wakeup. A wakeup can correspond to a native message with no portable event, a partial Wayland frame, or a disconnect.
- On Windows and macOS, `poll` reports the latest positive client width and height after a resize. It skips zero-size clients and combines changes between polls into one notification.
- Call `WindowHost::resize_surface(@mutable window, width, height)` to accept a new pixel size. Each dimension must be in 1..8192 inclusive. The call returns false on a closed window or invalid size. It leaves the native window size alone. Skip this call to keep presenting at the original size. A successful size change makes the new dimensions effective on the next submission. Repeating the current size leaves pending buffers alone.
- On Wayland a changed size gets two fresh shared buffers. The compositor can finish reading previously submitted pixels. The client never writes to that storage again.
- Pass exactly width × height top-down `u32` pixel words to `present`. Use opaque pixels (`0xFFRRGGBB`). The call borrows your pixels only until it returns. Success means submitted, not displayed. On Wayland, each submission writes into one of two shared buffers. If both are busy, `present` returns false; pump events to process compositor releases before retrying. On X11 the default visual must be depth 24.
- Call `close` once for each successful open, including after disconnect. The Win32 message pump dispatches thread messages; use a single window on that UI thread. Use the [AppKit host](platforms/darwin/appkit.omg) for Cocoa window ownership, event dispatch and software frames. Its `open` takes content dimensions directly. The [Win32](platforms/windows/gui_host.omg) and [AppKit](platforms/darwin/gui.omg) bindings live in `system`.

### Win32 clients

For a custom class, title, style or initial position, use `open_client` from
`{system}/window/platforms/windows/windows.omg` with the Win32 provider. Pass the
window storage, class and title byte slices, style, left, top, client width
and client height. Omit `WS_VISIBLE` to finish setup before showing the
window. Use the usual `WindowHost::poll`, `present` and `close` after success.

Each poll dispatches at most one native message. When `window.win32_dispatched`
is true, `window.win32_message` holds that thread message until the next poll.
Check its target before using it. The message preserves numeric parameters
only. Pointers passed to a callback can expire before poll returns.
A message can produce no portable event, for example the first half of a surrogate pair. Drain those messages too
before waiting for more input. Focus and resize notifications can arrive
without a message. Close the window even if Windows has already destroyed
the native handle.

## Window input

Import `{system}/window/input.omg`. Call `WindowHost::poll` on the UI thread and inspect
`event.kind` before reading the corresponding `event.input` fields. The caller
owns both records. Only the fields listed for the current event are meaningful.

| Kind | Payload |
| --- | --- |
| `KEY` | `physical` is a USB keyboard usage (e.g. 4 for the US A position), or 0 if unmapped. `native_code` preserves the platform code. `logical` is the layout's unmodified Unicode scalar (ASCII letters folded to lowercase), `SPECIAL + physical` for non-text keys, or 0 if unknown. `pressed` distinguishes down/up. `repeated` is set only when the native event explicitly identifies a repeat. |
| `TEXT` | `scalar` is one Unicode scalar, separate from the key action. `repeated` follows the character message on Windows and the originating key event on macOS. It is false on X11 and Wayland. Append text here, never by interpreting the physical key. |
| `MOTION`, `BUTTON` | `horizontal` and `vertical` are client coordinates from the top left in native window units. For motion, `motion_buttons` reports `left`, `right`, `middle`, `side_one` and `side_two` at that point in the event queue. Button events add `button` (1 left, 2 right, 3 middle, 4/5 side) and `pressed`. |
| `SCROLL` | Signed `horizontal` (right positive) and `vertical` (up positive) deltas. `unit` distinguishes wheel `STEPS`, precise `PIXELS` and Wayland `SURFACE` distances. `scroll_position` is `Client { x, y }` in the same coordinates as motion or `Unavailable` if the window system could not convert the point. |
| `FOCUS` | `focused` reports keyboard focus. Clear application-held keys and buttons on focus loss. |
| `CAPTURE_LOST` | Cancel a drag. Another window may now own capture. |
| `CANCEL` | Dismiss transient modes and cancel a drag. |

On a button press, `event.input.click_count` reports the native count.
Win32 reports 2 for a double-click message and 1 for a regular press.
AppKit provides the click count from the mouse event. X11 and Wayland
leave counting to the client and report 0. Releases always report 0.
Use the event time and client coordinates for application click policies.

Use `event.input.timestamp_ms` for intervals between key, text, motion,
button and scroll events from the same window. It holds the low 32 bits
of the native event time in milliseconds. Subtract modulo 2^32 across a
wrap. The clock origin depends on the provider. Text queued by a key
keeps that key's timestamp. Windows uses each character message's own
time. Wayland pointer entry reports a position without a timestamp, so
that motion event carries zero. Zero is also a possible clock value.

Use `event.input.motion_buttons.left` to tell a left-button drag from
ordinary motion. The flags are independent, so releasing one button
can leave another held. Windows and X11 use the motion event's button
mask where available. X11 side buttons, Wayland buttons and AppKit
chords depend on the transitions observed by the window. Focus loss
clears tracked presses. Only read `motion_buttons` on `MOTION`.

Key, button, motion and scroll events also report a `modifiers` mask
(`SHIFT`, `CONTROL`, `ALT`, `SUPER`). On Windows, motion, button and scroll
events take Shift and Control from the individual mouse message. Alt and
the Windows keys come from the thread's key state.
The library does not maintain a game
key-state table. A single key can produce no text or multiple text events.
Keep polling even on ticks without a redraw.

The Win32 adapter reads Unicode messages. The AppKit adapter reads key-event
characters and drains them before advancing the native event pool. X11 uses
XKB key symbols. Wayland binds one seat and reads the compositor's XKB keymap.
Linux resolves `libxkbcommon.so.0` at runtime. Without it, Wayland still reports
physical keys but cannot translate text, and X11 text is limited to directly
encoded Unicode and Latin-1 symbols. This is basic text entry, not an IME
composition or preedit interface. There is no synthesized repeat timer,
raw relative mouse capture, or multi-seat routing.

[Native input tests](../../../../source-rust/application/tests/fixtures/window_input/run)
exercise the message queues on Win32 and X11 and use a live Wayland keymap
with protocol test events.

### Pointer drags

Call `DragCapture::begin(@mutable window)` in response to a button press.
Start the drag if it returns true. Call `DragCapture::release(@mutable window)`
on button release or local cancellation. Release returns false when the window
no longer owns a drag. On `CAPTURE_LOST`, `CANCEL` or focus loss, stop the
interaction. A later release cannot remove capture from another window.

Win32 uses [SetCapture](https://learn.microsoft.com/en-us/windows/win32/api/winuser/nf-winuser-setcapture)
and checks the owner when polling because a transfer can occur synchronously.
[Wayland](https://wayland.freedesktop.org/docs/book/Protocol.html),
[X11](https://www.x.org/releases/X11R7.7/doc/xproto/x11protocol.html)
and [AppKit](https://developer.apple.com/library/archive/documentation/Cocoa/Conceptual/EventOverview/HandlingMouseEvents/HandlingMouseEvents.html)
route a drag to the original client. Release ends the application's tracking
on those systems. The window system still controls native delivery until
button release. Wayland reports loss if the pointer leaves during a tracked drag.

## Direct X11 and XWayland

For X11 clipboard text, import [selection.omg](platforms/linux/selection.omg)
and pin the X11 provider. This opt-in API links Xlib. Cache `clipboard(@window)`
after opening. Use `named` for a different X selection.

- Copy: `claim` takes ownership. Keep the bytes in your application and call
  `respond` on each matching `SELECTION_REQUEST` until `SELECTION_LOST` or
  close. Supports TARGETS and UTF8_STRING, not incremental transfers.
  Supply nonempty, NUL-free UTF-8 of at most 16,360 bytes.
- Paste: call `request`, then `read` on the matching `SELECTION_NOTIFY`.
  One request at a time per window. Negative means failure, including
  insufficient space; ignore the output on failure. Keep pumping and let
  the application decide when to stop waiting for another client.

The [two-window fixture](../../../../source-rust/application/tests/fixtures/linux_window/run/selection)
uses a private selection. Admit `ClipboardRead` and/or `ClipboardWrite` from
`{system}/window/desktop.omg` on the window dependency as needed.

## Wayland clipboard

Use [clipboard.omg](platforms/linux/wayland/clipboard.omg) on the Wayland
provider. For copy, admit `ClipboardWrite` and call `claim` in response to a
key or pointer button event. Success means submitted, not that the compositor
granted ownership. Keep the UTF-8 bytes available until replacement or
`SELECTION_LOST`. A new claim can fail until polling has reclaimed an old
source. Copy alone needs no paste subscription.

On `SELECTION_REQUEST`, call `take_writer` before polling again. Write the
requested text through the owned pipe and close it. Handle short writes and
peer closure. The next poll discards an unclaimed writer. Service requests
even when unfocused; don't block the UI thread on a slow consumer.

For paste, admit `ClipboardRead` and call `watch` once the seat and data device
manager are available. Keep polling. While focused, `request` borrows the
current text offer and returns a pipe reader. A closed reader means no
transfer was started. Read through EOF, check UTF-8 before treating the bytes
as text, and close the reader. The producer controls the length and timing;
avoid blocking the UI on it. See the [socket pair test](../../../../source-rust/application/tests/fixtures/linux_window/run/paste).

## Native Xlib

On Linux, `Xlib::open_display(0)` connects to the default X display and returns zero if unavailable. Keep the connection and its `protocols` on the owning thread. Use `create_window` for each top-level, set its title, then map it. Wait with `next_event`, or call `pending` before taking an event when doing other work. Reuse one `Event`; check the window ID and event type before interpreting it. A close request is advisory. Destroy each live window once and close the display last. See the [native example](../../../../source-rust/application/tests/fixtures/linux_window/run/x11/main.omg). This backend needs `libX11.so.6` and an X server, not a native Wayland connection.

For [software presentation](platforms/linux/surface.omg), keep the default surface alongside the display. Pass your own native 32-bit pixel words, row width in pixels, height and damaged rectangle to `present`. It supports the default depth-24 visual. Flush once after submitting the batch. The wrapper allocates no framebuffer and does not wait for completion; Xlib can still copy or convert data for transport.
