# System bindings

[The package plan](../build.omg) calls these modules to select providers
and connect their native operations to each target. Choose the platform,
then the service. Each module keeps both CPU architectures together where
they share the same OS API.

| Platform | Examples |
| --- | --- |
| [Windows](windows) | [Files](windows/filesystem.omg), [Tool Help snapshots](windows/tool_help.omg), [window queries](windows/window_management.omg), [GUI](windows/gui.omg) and [Winsock](windows/network.omg) |
| [Linux](linux) | [Files](linux/filesystem.omg), [sockets](linux/network.omg), [threads](linux/threads.omg) and [futexes](linux/wait_wake.omg) |
| [Darwin](darwin) | [Files](darwin/filesystem.omg), [Objective-C](darwin/objective_c.omg), [GUI](darwin/gui.omg) and [images](darwin/image.omg) |
| [WebAssembly](wasm) | [Memory and threads](wasm/primitives.omg), [WASI files](wasm/wasi_filesystem.omg) and [Preview 2 files](wasm/wasi_p2_filesystem.omg) |
| [UEFI](uefi) | [Boot services](uefi/boot_services.omg) |

## Calling a service

Application code imports a [system service](../README.md) or a platform
API from [families](../families). Architecture-specific entry points and
calling conventions live in [targets](../targets).

For a list of local process IDs and UTF-8 names, import
[`{system}/process_list.omg`](../process_list.omg). The Windows provider
uses a snapshot and closes its handle before returning. Pass larger
buffers and retry if the result is `InsufficientStorage`. Window ownership
is a separate observation with its own `WindowManagement` reach.

Windows programs can also import these APIs independently.

```omega
use {system}/families/windows/tool_help.omg;
use {system}/families/windows/window_management.omg;
```

[`get_current_process_id` and `read_processes`](../families/windows/tool_help.omg)
use the process-list reach. [`WindowsAndMessaging`](../families/windows/window_management.omg)
exposes User32 queries with native return values. For example,
`get_top_window(0)` returns the first top-level window or zero. A window
can disappear between calls. The [provider](../families/windows/process_list.omg)
shows how to bound a walk while the desktop is changing.

[UTF-16 conversion](../families/windows/utf16.omg) is shared by the
argument reader and Tool Help. It takes a span of code units and reports
the required UTF-8 byte count when the destination is short.

## Adding an import

Put the callable interface and shared implementation under the platform's
family. Keep the symbol name, library or syscall number and target
selection in the corresponding binding module. When adding a new module,
import it in [the package plan](../build.omg) and call its `configure`
machine. Shared POSIX adapters live in [families/posix](../families/posix).
Linux and Darwin each bind their own native calls.
