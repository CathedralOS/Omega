# System services

Import the service you need, for example `use {system}/filesystem/filesystem.omg;`.
The [package plan](build.omg) connects each service to the selected target.
Use the platform directory directly when you need a native API.

| Service | Public interface | Native implementation |
| --- | --- | --- |
| Files and directories | [Filesystem](filesystem/filesystem.omg) and [paths](filesystem/filesystem_host.omg) | [POSIX adapter](filesystem/platforms/posix/filesystem_adapter.omg), [Windows operations](filesystem/platforms/windows/raw/README.md) |
| Network | [Streams and datagrams](network/network.omg) | [Linux bindings](network/platforms/linux/bindings.omg), [Winsock bindings](network/platforms/windows/bindings.omg) |
| Processes | [Launch](program_launch/program_launch.omg), [exit](process_exit/process_exit.omg), [enumeration](process_list/process_list.omg) | [macOS snapshots](process_list/platforms/darwin/process_list.omg), [Linux snapshots](process_list/platforms/linux/process_list.omg), [Windows snapshots](process_list/platforms/windows/tool_help.omg) |
| Console | [Standard streams](console/console.omg) and [standard error](console/stderr.omg) | [Darwin bindings](console/platforms/darwin/bindings.omg) |
| Scheduling | [Threads](thread/thread.omg), [workers](worker_pool/worker_pool.omg), [strips](strip_pool/strip_pool.omg) | [Wait and wake](wait_wake/platforms), [CPU topology](cpu_topology/platforms) |
| Windows and events | Platform APIs | [Win32](window/platforms/windows/gui.omg), [AppKit](window/platforms/darwin/gui.omg), [Linux X11 and XWayland](window/platforms/linux/x11.omg) |

On Linux, `Xlib::open_display(0)` connects to the default X display and returns zero if unavailable. Keep the connection and its `protocols` on the owning thread. Use `create_window` for each top-level, set its title, then map it. Wait with `next_event`, or call `pending` before taking an event when doing other work. Reuse one `Event`; check the window ID and event type before interpreting it. A close request is advisory. Destroy each live window once and close the display last. See the [native example](../../../source-rust/application/tests/fixtures/linux_window/run/x11/main.omg). This backend needs `libX11.so.6` and an X server, not a native Wayland connection.

For [software presentation](window/platforms/linux/surface.omg), keep the default surface alongside the display. Pass your own native 32-bit pixel words, row width in pixels, height and damaged rectangle to `present`. It supports the default depth-24 visual. Flush once after submitting the batch. The wrapper allocates no framebuffer and does not wait for completion; Xlib can still copy or convert data for transport.

Linux reports process command labels from procfs. macOS reports process names from libSystem, with U+FFFD when a name is unavailable. Both replace invalid UTF-8 labels with U+FFFD. These labels are not paths. Enumeration grants no access to a process and does not query desktop windows.

On macOS the ID list must fit in a single native call. A full 16,384-ID scratch buffer returns an overflow error, not a complete list. Grow the caller buffers only for `InsufficientStorage`.

Within a service, `platforms/<os>/` holds native declarations, adapters and
Build bindings. Shared Unix code lives under `platforms/posix/`. Follow the
imports for CPU-specific files, such as the [Linux x86-64 entry](entry/platforms/linux/x86_64/entry.omg).

[Source libraries](../README.md)
