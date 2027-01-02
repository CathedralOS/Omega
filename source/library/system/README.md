# System services

Import the service you need, for example `use {system}/filesystem/filesystem.omg;`.
Each service keeps native calls, ABI types and resource adapters under `platforms/<target>/`.
Import a target API directly for OS-specific behavior, or use the portable API and let the build select a provider.
Both routes use one `system` dependency with the services the caller admits.

For example, import `{system}/window/window.omg` for automatic desktop selection or
`{system}/window/platforms/linux/x11.omg` for direct X11 calls.
Use `{system}/audio/pcm.omg` for portable streams or `{system}/audio/platforms/linux/alsa.omg` for ALSA.
Application layout and startup preferences belong to the caller.

For confined operations relative to a held directory, use
[DirectoryHost](filesystem/live_directory.omg) with `OpenOptions` or the
`read_directory()` preset. Each host translates the options locally.
The [Linux guest decoder](filesystem/platforms/linux/directory_options.omg)
rejects unknown flags before dispatch to a host.

The [package plan](build.omg) connects each service to the selected target.
Use the platform directory directly when you need a native API.

| Service | Public interface | Native implementation |
| --- | --- | --- |
| Files and directories | [Filesystem](filesystem/filesystem.omg), [paths](filesystem/filesystem_host.omg), [file mappings](filesystem/mapping.omg) and [directory changes](filesystem/watch.omg) | [POSIX adapter](filesystem/platforms/posix/filesystem_adapter.omg), [Windows operations](filesystem/platforms/windows/raw/README.md) |
| Random bytes | [Random](random/random.omg) | [Linux](random/platforms/linux/random.omg), [macOS](random/platforms/darwin/random.omg), [Windows](random/platforms/windows/random.omg) |
| Network | [Streams and datagrams](network/network.omg), [socket readiness](network/readiness.omg) | [Linux bindings](network/platforms/linux/bindings.omg), [Winsock bindings](network/platforms/windows/bindings.omg) |
| Child processes | [Spawn, pipes and wait](console_process/console_process.omg) | [POSIX](console_process/platforms/posix/console_process_adapter.omg), [Windows](console_process/platforms/windows/console_process_native.omg) |
| Processes | [Launch](program_launch/program_launch.omg), [exit](process_exit/process_exit.omg), [enumeration](process_list/process_list.omg) | [macOS snapshots](process_list/platforms/darwin/process_list.omg), [Linux snapshots](process_list/platforms/linux/process_list.omg), [Windows snapshots](process_list/platforms/windows/tool_help.omg) |
| Console | [Standard streams](console/console.omg) and [standard error](console/stderr.omg) | [Darwin bindings](console/platforms/darwin/bindings.omg) |
| Scheduling | [Thread creation and joining](thread/README.md) | [Wait and wake](wait_wake/platforms), [CPU topology](cpu_topology/platforms) |
| Audio input and output | [Service permissions](audio/audio.omg); [portable PCM streams](audio/README.md) | [WinMM](audio/platforms/windows/wave.omg), [Audio Queue](audio/platforms/darwin/queue.omg), [NSSound](audio/platforms/darwin/sound.omg) |
| Windows and events | [Portable windows](window/README.md) | [Win32](window/platforms/windows/gui.omg), [AppKit](window/platforms/darwin/gui.omg) |
| Executable installation | [W^X code placement](executable_installation/executable_installation.omg) and [hosted provider facade](provider/provider.omg) | [Platform bindings](executable_installation/bindings.omg) |

Native input calls live under [input/platforms](input/platforms). The [window API](window/README.md) handles desktop protocols, events and presentation.

Admit `Random` in your system dependency and import `{system}/random/random.omg`.
Use `blocks? |random|::fill(@mutable bytes[..])` to fill a caller-owned slice.
An empty request succeeds without a host call. On failure discard the entire
destination: a prefix may already have been written. `Random::read` exposes
a single request when the caller wants to handle short reads directly.

Use `PipeProbe::wait_activity` between attempts to drain child stdout and
stderr. A zero handle omits a reader. Recheck the process, pipes and deadline
on every return. When also feeding a nonblocking stdin, `wait_or_write` waits
on one reader and attempts the next byte. Advance the input only on true.
Use each pipe from a single owner. Windows waits for overlapped I/O or child
exit and settles pending requests before returning. Unix polls descriptors.

Linux reports process command labels from procfs. macOS reports process names from libSystem, with U+FFFD when a name is unavailable. Both replace invalid UTF-8 labels with U+FFFD. These labels are not paths. Enumeration grants no access to a process and does not query desktop windows.

On macOS the ID list must fit in a single native call. A full 16,384-ID scratch buffer returns an overflow error, not a complete list. Grow the caller buffers only for `InsufficientStorage`.

Within a service, `platforms/<os>/` holds native declarations, adapters and
Build bindings. Shared Unix code lives under `platforms/posix/`. Follow the
imports for CPU-specific files, such as the [Linux x86-64 entry](entry/platforms/linux/x86_64/entry.omg).

[Source libraries](../README.md)

### Terminal input and size

[TerminalInfo](console/terminal.omg) tests stdin and stdout separately.
`output_size` reports visible columns and rows, not scrollback. Zero means
unknown. Use the ordinary console for bytes. Changing mode also needs
`TerminalControl`: call `enter_raw` and consume the successful restore
token with `restore` on every exit, checking its result. Keep the same
standard input attached throughout. Serialize mode changes and unwind
nested changes in reverse order. A crash cannot guarantee restoration.

Unix uses raw termios (including disabling output postprocessing). Windows
turns off processed input, line editing and echo; it does not change the
code page or enable virtual terminal escape processing.

### Primary display and clipboard

On Windows and macOS, [Desktop](window/desktop.omg) reports the native
primary display dimensions (not window bounds) under `WindowManagement`.
Windows follows the process's DPI context. Zero means unavailable.

`ClipboardRead` and `ClipboardWrite` are separate permissions. Pass a nonempty
buffer to `ClipboardRead::try_read_text`. `Copied` gives the UTF-8 byte count without
a terminator. `NeedsSpace` gives the required capacity and leaves the buffer
unchanged. A retry observes fresh clipboard contents, so check its result too.
`NoText` means the host supplied no text in the requested format. Ignore the
buffer on `Failed`, including an empty destination or a conversion error.
`Desktop::read_text` still returns the count or a negative value on failure.

Write nonempty, NUL-free UTF-8. Supply the
owning HWND on Windows (zero is rejected); macOS ignores this parameter and
uses the first general pasteboard item's UTF-8 plain text flavor. Call on
the UI thread. A failed publication after clearing can leave the clipboard
empty. Linux clipboard and display protocols are window-system concerns.

### Reserving address space

Use [pages](virtual_memory/pages.omg) to reserve inaccessible address space.
`reserve` rounds the length up to a multiple of `page_size()`. Use `commit`
for the entire reservation or `commit_range(reservation, offset, length)`
for one writable interval. Both arguments are bytes and must be page-aligned.
An empty or out-of-bounds request returns the reservation without granting
storage. A successful call gives you a vacant extent and its receipt.
Keep the receipt, retire any live contents and return the same complete extent
to `retire` with `ReadOnly`, `NoAccess` or `Decommit`. Mismatched ranges
return the original pair without changing page permissions. A matching
receipt applies protection only to the returned interval, then restores
ownership of the entire reservation. Check out only one interval at a time.

Check `applied`: even on OS failure the returned reservation permits only
recommit or release. On Unix, decommit removes access and requests discard
with MADV_DONTNEED; do not rely on zero contents after recommit or on
immediate physical reclamation. Windows uses MEM_DECOMMIT. On Linux ARM64 the page
query uses libc to handle different kernel page sizes. No executable protection or partial-page operations.

### Loading a native library

[The loader](loader/loader.omg) opens an absolute path to an image you trust.
Use a drive-rooted UTF-8 path on Windows. Loading and releasing can execute
library code, so callers must admit `NativeImageLoad` and `ForeignCodeExecution`.
Linux uses the glibc 2.34 loader symbols; applications that don't use the
loader don't need those imports.

`symbol` borrows the library and returns a numeric address, or zero for
unavailable symbols. Names must be 1–511 bytes without NUL. The address
doesn't prove a signature or authorize a call. Finish every use before
consuming the library with `close`. This drops one OS reference, not a
guarantee of unloading. See the [host example](../../../source-rust/application/tests/fixtures/system_loader/run/native_image/main.omg).

### Waiting on sockets

Configure every entry of a caller-owned `[Slot]` with `Readiness::watch` and
pass just the active slice to `Readiness::wait`. The timeout is in milliseconds;
zero probes without waiting. A successful count of zero means timeout. Check
`Readiness::events` for each index only after a successful wait. Slots are
native scratch, not ownership: keep the sockets open until the wait finishes.
Use `set_nonblocking` when an operation must not wait. Another reader may
consume the data first, so a ready socket can still return `WouldBlock`.

For outgoing TCP, `Tcp::start(peer)` opens a nonblocking socket. A
`Connected` flow stays nonblocking. For `PendingConnection`, call
`finish(attempt, timeout_ms)` or watch the socket for writes alongside
others and call `finish(attempt, 0)` when notified. Completion checks
the socket error; writability alone does not establish success. A timeout
returns the pending attempt. Wait again or consume it with `Tcp::cancel`.
Errors close the socket. This timeout does not cover name resolution.

Use `set_no_delay` to toggle TCP_NODELAY. `shutdown_write` ends the send
direction without closing the receive side. Still close the flow when done.

### Named local streams

[LocalStreams](network/local.omg) uses filesystem socket paths on Linux,
macOS and Windows with AF_UNIX support. Use a caller-controlled directory
on a filesystem that supports socket entries. Paths must be nonempty and fit
in 103 bytes on macOS or 107 on Linux and Windows; longer names fail without
truncation. Use UTF-8 on Windows.

Call `listen` or `connect`, then use the same accept, transfer, readiness and
close operations as for TCP. IP endpoints are unspecified. A pathname isn't
proof of peer identity. The library never unlinks an existing name: the owner
removes its entry after closing the listener, as in the [example](../../../source-rust/application/tests/fixtures/network/run/local_stream/main.omg).

### Child CPU limits

`ConsoleProcessService::spawn_limited` takes the same arguments as `spawn`
plus a per-process CPU limit in whole seconds. Zero keeps ordinary launch
behavior. On Linux and macOS the child sets both soft and hard CPU limits
before executing the program. On Windows the job limits each process's
user-mode CPU time before the first thread resumes. This is neither a
wall-clock timeout nor a total budget shared by the process tree.

If the OS refuses setup, launch returns an error. The
[example](../../../source-rust/application/tests/fixtures/console_process/run/cpu_limit/main.omg)
checks the child's visible limit on Unix and exercises limited launch on Windows.

### Anonymous pipes

`blocks? ConsoleProcessService::create_pipe()` returns a reader and a writer
without starting a child or requiring `ProgramLaunch`. Use `write_pipe` and
`read_pipe` on the endpoints. Close the writer to let the reader observe EOF
after draining the remaining bytes, then close the reader. Pipe capacity is
finite: arrange a concurrent reader before making a potentially blocking write
that might fill the pipe.

### Mapping a file

Use `map(file)` on a nonempty regular file. The read-only mapping keeps its
own OS reference; the file may close immediately. `length` reports the size
at mapping time. `read` copies a range into the caller's buffer, checking the
offset and full length before calling the OS. A failed read may change a
prefix of the destination. The mapping isn't a snapshot or a stable slice.
Consume it with `unmap` and check the result.

Use `map_range(file, offset, length)` for a nonempty subrange, or
`map_writable` on a read/write file to share changes. Neither extends the
file. View offsets are relative to the requested range, not the alignment
padding. `write` and `flush` need `FilesystemContentWrite` and reject
read-only views. A failed write can be partial. `flush` requests writeback
of the view, including any aligned prefix; it is not a file metadata or
power-loss guarantee.

The [example](../../../source-rust/application/tests/fixtures/filesystem/run/mapped_file/main.omg)
uses `OsPageMemory`, `FilesystemMetadataQuery` and `FilesystemContentRead` for
the mapping, plus the permissions needed to create and remove its test file.

### Watching a directory

Arm `DirectoryChanges` before scanning the directory. `wait` latches
`Rescan` for immediate entry changes. A timeout in milliseconds leaves the
watch armed; zero probes. Call `advance` after a notification and **before**
rescanning. Continue waiting on the same watch. Close it when done or on
error. These are namespace notifications, not content tracking or a journal.

Give `advance` at least 272 bytes. Smaller buffers return an error without
clearing the notification. Linux and Windows return `Entries { count }`.
Parse that prefix with `entry` starting at zero, passing each `next` offset
until `count`. Linux names are OS bytes; nonzero rename cookies can cross
batches. Windows names are UTF-8 and rename sides have no cookie. Each
Windows watch keeps one 16 KiB native request buffer. Overflow, conversion
failure or a batch too large for caller storage requires a full rescan.
macOS kqueue reports a change without names. `advance` returns `Batch::Rescan`;
the caller decides whether to enumerate and compare entries. Close and rearm
on invalidation or bad records.

The caller needs `DirectoryEnumeration` and `FilesystemMetadataQuery`.
See the [working example](../../../source-rust/application/tests/fixtures/filesystem/run/directory_changes/main.omg) for the
wait and close sequence. The example also requests permission to create
and remove its test directory.
