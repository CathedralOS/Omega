# Launching a program from a Build

A Build launches tools by path in its namespace. The invoker binds each logical
path to a specific executable and sets its limits. Stock invocations start with
an empty launch table.

## Source interface

Core declares the memberless boundary trait `ProgramLaunch` for launch reach,
and the host installs one launcher per activation. `{omega}/build/program.omg`
exposes the operation:

```omega
public data RunResult {
    case NotRun;
    case Exited(status: u32);
    case StartFailed;
    case AbnormalExit;
    case TimedOut;
}

boundary trait Launcher {
    machine launch_program(path: @[u8], arguments: @[@[u8]]) -> RunResult
        reaches ProgramLaunch
        blocks?
        ensures !(result in RunResult::NotRun);
}

public machine launch_program(path: @[u8], arguments: @[@[u8]]) -> RunResult
    reaches ProgramLaunch
    blocks?
    ensures !(result in RunResult::NotRun)
{
    blocks? Launcher::launch_program(path, arguments)
}
```

The launcher borrows path and argument views for the call. Arguments must be
UTF-8 without embedded NULs. The host supplies the program name separately and
launches the bound executable directly, preserving empty arguments and spaces.
Shell parsing, PATH lookup, and file-association dispatch never occur. If the
host cannot encode the arguments for the bound program's calling convention, it
returns `StartFailed`.

## Hosted argument boundaries and encoding

Named decision `hosted-argument-convention`.

A portable argument reader preserves one element per argument, in order,
including empty elements. An empty element is distinct from end of input and
from insufficient caller storage. On POSIX the native reader exposes the
original NUL-free bytes, including non-UTF-8 pathnames.

On Windows the portable reader obtains the original UTF-16 command line with
`GetCommandLineW` and applies the Microsoft wide C startup argument rules.
Slot zero uses the special program-name rule, which lets quotes protect spaces
in the name. Later arguments use the ordinary C rules for whitespace, quotes,
and runs of backslashes before quotes. For example, the raw line
`editor.exe "notes draft.txt" ""` yields three elements: `editor.exe`,
`notes draft.txt`, and the empty string. The launcher quotes arguments for this
convention so spaces, literal quotes, and trailing backslashes round-trip.
[Microsoft C argument rules](https://learn.microsoft.com/en-us/cpp/c-language/parsing-c-command-line-arguments)

The reader converts each Windows argument to UTF-8. A valid surrogate pair
represents one Unicode scalar. An unpaired surrogate produces an explicit
encoding error identifying the argument index. Conversion must preserve the
original characters. Native code that needs the exact UTF-16 code units may
read the raw line under the platform's command-line access contract.

### Linux CLI entry

At native Linux process startup the kernel supplies `argc` and `argv` on the
initial stack. Build selects the argument-bearing entry with
`linux_x86_64::CliEntry` or `linux_arm64::CliEntry`. Its compiler-generated adapter
lends the entry a read-only list of read-only byte slices (`@[@[u8]]`). The
installed contract covers the `argc` pointer slots and each string through its
terminating NUL. The adapter determines each length before lending the bytes
and excludes the terminator. It preserves the supplied slot zero, ordering,
empty arguments and non-UTF-8 bytes. The borrows last only as long as their
backing. The same entry works when a Build launches the executable without
procfs. [Entry contract](entry_roots.md#entry-shape-and-arrival-bridge)

A program with a parameterless entry may read Linux’s `/proc/self/cmdline`
when procfs is mounted and accessible. That file reflects the process’s
current argument storage, which the process can modify. Choosing a parameterless
entry does not install an Omega service that saves or reconstructs the startup
arguments. Psi takes its UTF-8 list from its launcher on every host.
[Linux procfs command line](https://man7.org/linux/man-pages/man5/proc_pid_cmdline.5.html) ·
[Interpreted program arguments](command_line.md#interpreted-program-arguments)

## Grant and delegation

`omega build --allow ProgramLaunch` raises the root ceiling, and each
`--program <logical-path> <executable>` adds one grant—for example,
`--program /tools/packer ./tools/linux/packer` binds `/tools/packer` to that
executable. The host resolves the external locator at grant creation and pins
the executable's identity and runtime files through launch; replacing the file
at that path later cannot authorize the new binary. Duplicate logical bindings
reject. Embedding hosts may supply the same table directly.

Repeated `--program-read <path>` and `--program-write <path>` select readable
inputs and writable outputs for the preceding grant in the activation's
[logical filesystem](scoped_execution.md#snapshot-and-staging-protocol).
`--program-timeout <milliseconds>` sets a positive wall-time limit; omitting it
applies a finite host default. The child sees only granted paths inside the
caller's view plus bounded private scratch—no ambient working directory,
credentials, environment, inherited handles, or network access. The host
enforces the grant across the entire launched process tree and manages its
lifetime through completion, timeout, or cancellation. Declaring reach or
approving a path alone does not provide confinement.

At registration, a parent may delegate program paths from its launch table; an
omitted or empty list delegates none, and paths the parent lacks reject. The
child gets only selected bindings with the same executable identities and at
most the parent's resources and limits. For example, a parent holding packer and
shader compiler grants can pass `["/tools/packer"]` to its textures dependency.
Child directory remaps apply to delegated names: if `/tools` maps to `/sdk` in
the child, the delegated packer is `/sdk/packer`. Read-only mappings convey no
launch grant, and later handoffs each need explicit delegation.

Explicit delegation records the consuming project's approval for that child
within those bounds. Before entry, the driver checks reachable `ProgramLaunch`
effects against the Build's ceiling. Each executed `launch_program` call looks
up the path in the activation's launch table; missing grants fail at runtime,
reporting the Build and logical path before any process starts. Literal and
computed paths obey the same rule, and untaken branches perform no lookup. The
host must be able to enforce the full grant before starting the process. Earlier
authorized effects stay observable, and launch never searches the external
filesystem for an equivalent path.
[Staged approval](../packages/acceptance.md#restricted-build-acceptance)

## Completion

The call waits for the launched program:

- Normal exit yields `Exited` with the host exit status as a `u32`, including
  nonzero codes.
- Invalid argument encoding or an admitted launch that fails to start yields
  `StartFailed`.
- Observed abnormal termination yields `AbnormalExit`.
- Exceeding the deadline stops the launched process tree and yields `TimedOut`.

The Omega call has no crash routes, so a crashed child never crashes its caller.
Build cancellation follows ordinary activation interruption.

The first case, `NotRun`, is the
[ordinary zero value](../language/data_and_literals.md), so fresh storage
records no attempt. Every normal return from `launch_program` proves the
stronger postcondition in its signature. Because callers can construct result
data directly, `Exited(0)` alone never proves any output was written or sealed;
publication still requires ordinary
[output completion](scoped_execution.md#staged-products-and-failure).

## Runtime Product launches

Standalone interpreted Products (`omega run program.omg` and `omega run program.psi`)
use `{system}/program_launch/program_launch.omg`'s `ProgramLauncher` boundary trait
(`launch_program` and `launch_captured`). `launch_captured` captures stdout and
stderr into caller-borrowed `@mutable [u8]` buffers and returns a
`CapturedRunResult` recording `outcome`, `stdout_len`, `stderr_len`,
`stdout_truncated`, `stderr_truncated`, and OS-measured child `elapsed_ns`,
`cpu_ns`, and `peak_rss_bytes`.

`omega run --run-allow ProgramLaunch` gates the launch privilege directly for
the runtime Product (named decision `runtime-program-launch-privilege-gate`).
Reaching `ProgramLaunch` without `--run-allow ProgramLaunch` refuses before
guest entry. Once granted, a runtime Product may launch executables located
inside its mapped directories—including binaries compiled during the same run—
under direct-launch confinement (no shell parsing, no `PATH` lookup, no ambient
environment, and bounded wall-time timeout), without requiring a mandatory
per-executable startup whitelist.

Optional `--run-program <logical-path> <executable>` (with optional
`--run-program-read <path>`, `--run-program-write <path>`, and
`--run-program-timeout <milliseconds>`) remains available when a caller
explicitly wants to bind a logical alias or pin specific executables for an
untrusted `.psi` artifact; when explicit `--run-program` bindings are supplied,
calls targeting those logical paths use the pinned executable identity, and
ungranted paths outside the mapped directories still refuse before starting any
process. Build-time `omega build` keeps mandatory per-executable `--program`
pinning for third-party build scripts. Build and runtime grants stay isolated
([Embedding](embedding.md#products-and-composition)): `--run-allow ProgramLaunch`
and `--run-program*` never grant authority to `build.omg`, and Build
`--allow ProgramLaunch` grants never carry over into the runtime Product.

### Interpreter sandbox versus native OS process control

Named decision `interpreted-vs-native-process-control`.

The interpreter's host sandbox (`omega run` and Builds) stays strictly
synchronous wait-to-exit and does not expose child `stdin`, file-backed stdio
redirection, or live child `stdin`/`stdout`/`stderr` pipes. Interpreted
launches pass data across the boundary through granted paths rather than
interactive Unix or Windows stdio pipes.

Full child-process management — live linear `ChildProcess` handles (`wait` and
`terminate`, backed by OS process-container teardown on fault or exit) together
with opt-in `stdin`/`stdout`/`stderr` byte streams — belongs in native per-OS
platform libraries under `source/library/system/` following the
[three-layer platform services model](platform_services.md#three-layers):

- **POSIX (Linux, macOS):** `pipe` + `posix_spawn` + process-group containment.
- **Windows:** `CreatePipe` + `CreateProcessW` (`STARTUPINFO`) + Job Object
  containment.
- **Cathedral:** Purely a userspace formality with zero kernel changes — a
  parent Matrix or launcher allocates capability-scoped IPC byte-stream
  channels for whichever streams it attaches and exposes them through its
  child's bootstrap `ACQUIRE` service handshake (`stdin`/`stdout`/`stderr`
  parts). Non-console Cathedral applications never import `Console` or acquire
  those channels and pay zero cost.

Host scripts that need interactive child processes or streaming pipes compile
as native Omega programs against that library rather than expanding the
interpreter sandbox. Existing `launch_captured` on `ProgramLauncher` remains
a legacy bounded interpreter convenience until native per-OS process libraries
supersede it.
