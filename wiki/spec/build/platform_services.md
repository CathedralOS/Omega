# Platform services

Libraries expose one portable API over operating-system services. The filesystem
is the first example; clocks, consoles, and networking follow the same pattern.
These libraries have no compiler privilege—they are ordinary packages under
[provider selection](provider_selection.md), where each selected provider covers
its full schema.

## Standard streams

The standard library's `Console` trait offers portable byte I/O: reads reach
`StandardInput`, and writes reach `StandardOutput`. These name the invocation's
standard byte streams, which the host may connect to a terminal, pipe, file, or
supplied endpoint. Redirection preserves the declared service, and the host
supplies endpoints separately from the caller's reach ceiling.

Standard error, diagnostic logging, graphical output, and routed device events
sit outside these two contracts. Any host that preserves byte-stream semantics
can provide `Console`. Read outcomes follow the
[bounded input contract](../resources/bounded_input.md).

Interpreted Builds can import `use {omega}/language/core/sandbox/streams.omg as sandbox;`.
`|sandbox|::SandboxOutput::write` appends bytes to the caller's bounded
diagnostic sink. The system package's `InterpreterConsole::write_byte` passes a
one-byte view, and `write_line` adds the trailing LF. Code reaching
`SandboxInput` requires an input endpoint supplied by the caller.
[Build sandbox bindings](scoped_execution.md#build-sandbox-bindings)

## Network reach

A helper can reply on a flow its caller already opened without gaining the
power to pick who receives that reply. A **flow** is a path for exchanging data
with a peer—such as a connected socket. These network reach rules cover both
hosted sockets and in-application protocol stacks.

Import `{omega}/language/core/authority/network_authority.omg` for the memberless core
boundary trait `Network` and its five memberless children. Each child names one
operation; reaching any child also reaches `Network` under the
[boundary-parent rules](../language/effects.md#boundary-services-with-parameters):

| Service | What the operation permits |
| --- | --- |
| `NetworkResolveName` | Submit a name to a resolver service, which can observe the name even if the caller never contacts the peer. |
| `NetworkInitiateContact` | Open an outbound flow or choose the destination of an outbound datagram, bounded by the caller's grant. |
| `NetworkServe` | Expose an endpoint to incoming contact or accept a flow on an existing listener. |
| `NetworkSend` | Supply application bytes for transmission on a flow or to a datagram destination. |
| `NetworkReceive` | Receive application bytes from a flow or datagram endpoint. Receiving a reply on an existing flow requires only this reach. |

Passing a sender or listener delegates only the authority that value carries; a
destination address grants no authority, and passing these values adds no
network reach. Each operation's reach (before adding boundary parents) is:

| Operation | Required reach |
| --- | --- |
| Send bytes on a sender whose peer is already fixed | `NetworkSend` |
| Open an outbound flow to a chosen peer without supplying application bytes | `NetworkInitiateContact` |
| Send a UDP datagram with a caller-supplied destination | `NetworkInitiateContact + NetworkSend`, even without a separate connect call |
| Reserve a local address or port without opening it to incoming contact | `Network` |
| Enable incoming contact, or take a new connection from an existing listener | `NetworkServe` |

A socket library may declare `SocketBind` under `Network`, and `SocketListen`
and `SocketAccept` under `NetworkServe`; boundary operations declaring those
refinements propagate them to callers. Other libraries may use the core traits
directly. Any bind that also opens an endpoint to incoming contact must include
`NetworkServe`.

Portable and raw platform requirements declare the full union of what each call
can do. A Windows `ConnectEx` binding accepting an initial payload reaches both
`NetworkInitiateContact` and `NetworkSend`; a binding whose checked contract
forbids that payload may expose only `NetworkInitiateContact`. Passing an empty
buffer to the broader binding still uses its declared row. In-process transports
send on already-authorized flows under the same `NetworkSend` contract. The
receiver checks the provider's
[physical network authority](permissions.md#physical-network-authority)
separately.

Reading a caller-supplied table for an address is ordinary computation, whereas
calling a resolver boundary contributes its declared reach even when backed by a
recording. The
[critical audit policy](../packages/review.md#critical-service-audit-policy)
highlights `Network` in both Build and Product code. The
[default Build environment](execution.md#restricted-build-requests) disables
both live networking and subprocesses; callers delegate
[live networking](scoped_execution.md#live-networking-in-a-build) and
[program launches](program_launch.md#grant-and-delegation) separately.
[Standalone Products](command_line.md#runtime-directory-mappings) likewise start
with live networking and program launch disabled and require explicit grants.

## Three layers

1. **Portable service.** The sole API applications call (such as `Filesystem`),
   designed for Cathedral and identical across targets.
2. **Raw per-OS services.** One boundary trait per OS family under
   `source/library/system/families/<family>/` (such as
   `PosixFilesystemHost`, `WindowsFilesystemHost`, and
   `CathedralFilesystemHost`). Each declares only what that OS provides, and the
   bound provider covers all of it without stub or sentinel rows. Raw handle
   types (`PosixDescriptor`, `WindowsHandle`) stay per family and never appear
   in the portable API. Family-only operations are reachable only through that
   family's raw trait.
3. **Target implementations.** Ordinary named implementations under
   `source/library/system/targets/<target>/` (or `families/<family>/` when shared
   across compatible architectures of one OS family) adapt each raw service to the
   portable one. Build chooses them with explicit target-keyed provider rows—
   neither folder names nor OS-prefixed declarations perform selection. One
   implementation may serve multiple compatible targets.

## Provider-closure transport

Applications call only the exact `PortableService` requirement application. The
selected target implementation's checked provider closure retains every raw
requirement call and selected raw provider it needs. Installing the portable
slot pins that full transitive closure to the portable provider's era; changing
any raw provider, contract, or target row alters the closure and requires fresh
admission. Artifact and cache identity, cycle detection, replacement checks,
review, and authority evidence all include those transitive dependencies.

This closure is static provider-plan structure beneath the portable slot—not a
source field in portable data, a target-varying type argument, or a synthesized
routing value. Portable calls may invoke only the raw rows retained in that
checked closure under their declared reach and physical-authority evidence. No
provider name, target default, or family spelling grants extra calls.

Code needing a separately selected raw-family role names a distinct requirement
application or wrapper trait and calls it statically, using ordinary protocol
handles or sessions for runtime multiplicity. That is a different API from the
portable facade. Closure transport never exposes private raw slots to
application source, hides ambient services, or weakens authority and review
checks.

Portable declarations and application-visible data therefore stay identical
across targets; only provider planning picks the raw family. Missing or
unsupported target closures reject instead of adding sentinel providers,
demanding every family's binding, or altering portable carriers.

Raw requirements explicitly declare the capabilities their operations reach.
Filesystem reads, writes, metadata queries/mutations, directory enumeration,
and namespace mutations use their corresponding core service identities, and
multi-purpose calls declare their conservative union. Platform family names are
provider-selection identities, not automatic service effects, and pure error
translation or arithmetic gains no reach just by being selected. Checked
providers must fit declared rows; foreign supply and exercised physical
authority are audited separately. The operation classifications in
[filesystem authority](permissions.md#portable-filesystem-control-and-lifecycle-authority)
still govern locking, durability, and release—placing an operation inside a
filesystem interface never turns it into content access.

## Zero-initialized portable shapes

Portable inputs and results use zero-initialized shapes:

- **Handles:** zero means absent; no sentinel values like `-1` appear in the
  portable API.
- **Inputs:** zero-initialized options or modes select defaults, so common calls
  pass zeroed storage.
- **Results:** zero is the failure case, so untouched result storage fails
  closed.
- **Unsupported operations:** unsupported target operations return the portable
  `Unsupported` error kind as part of the portable contract, never from a
  raw-service stub.

On Cathedral, the portable shape is native; other operating systems pay a small
translation cost for a unified ideal API.

## Filesystem mapping

| Concern | Linux, macOS | Windows | Cathedral |
| --- | --- | --- | --- |
| `File` storage | descriptor + 1 (descriptor 0 is a valid file) | `HANDLE`; success is never 0 and `INVALID_HANDLE_VALUE` maps to failure | native handle; zero is absent |
| Zero `OpenOptions` | read-only, mode `0o666` before process umask | read-only, default sharing | native defaults |
| Paths | NUL-free bytes | re-encoded to UTF-16 | native |
| Errors | `errno` mapped to `ErrorKind` | Win32 error mapped to `ErrorKind` | native |
| Directory enumeration | Zeroed storage is unstarted. A successful open establishes a live OS cursor. | same | same |

### Filesystem values and partial results

`read`, `write`, `read_at`, and `write_at` may transfer fewer bytes than
requested. A buffer whose length exceeds a native count field stays valid: the
adapter submits a representable prefix and returns the actual count. Reads still
reject counts exceeding the buffer, and positioned calls still reject negative
offsets. `write_all` loops until all bytes are written or an error occurs,
refusing zero progress. `copy` copies the initialized prefix returned by its
bounded read—which may be short—and reports that exact length.

`DirEntry.name` holds up to 765 bytes, with `name_len` counting bytes excluding
any NUL terminator, accommodating the longest component (255 UTF-16 code units
need at most 765 UTF-8 bytes). A supplementary Unicode scalar occupies two
UTF-16 code units and four UTF-8 bytes; adapters must preserve scalars without
truncating either encoding. POSIX names keep their original bytes. Malformed
native records or invalid UTF-16 fail instead of returning a partial name.
`Filesystem::open_dir` returns either an error or a linear `ReadDir` owning
a fresh cursor for that directory. Only the selected opener may establish
that owner. Clients may move it, lend it to `read_dir_next`, and pass it to
`close_dir`, which consumes it. The native descriptor stays fixed until close.
Only the selected advance and close operations may read it. Only the selected
advance operation may change unread records, the offset, and the end state.
Advancing it consumes entries from the same open directory, including any
unconsumed records from the last host read. Two opens on the same path have
independent positions. End of directory and host failure are distinct results.
Once a stream reports end, further advances on it also report end.
The caller can close the stream at any position, including before its first
entry. Neither enumeration order nor directory snapshots are promised.

`set_times` takes signed whole Unix seconds, including pre-1970 values,
independent of OS encoding or filesystem range and precision. Adapters unable to
represent a timestamp return `Unsupported` without applying either update—never
clamping or reporting no-op success. Windows therefore returns `Unsupported` for
the 1601 epoch (where zero FILETIME means "leave unchanged"), earlier times, and
values exceeding whole-second FILETIME. The host filesystem may still refuse an
update or round stored precision; conversion success promises neither host
acceptance nor exact subsequent metadata. Invalid handles and host errors keep their ordinary error meanings.

## WebAssembly and WASI services

WebAssembly targets follow the same three-layer service model—portable traits, target-family raw interfaces, and Build-selected target implementations under `source/library/system/targets/<target>/`—with zero ambient imports:

- **WASI Preview 1 (`wasm32_wasi`, `wasm64_wasi`):** Target implementations adapt `ProcessExit`, `Console`, `Args`, `Clock`, and `Filesystem` to `wasi_snapshot_preview1` imports (`proc_exit`, `fd_write`, `args_sizes_get`, `args_get`, `clock_time_get`, `path_open`, `fd_read`, `fd_close`, `fd_seek`, `fd_prestat_get`, `fd_prestat_dir_name`, `fd_readdir`). Only imports reachable in the selected provider closure appear in the emitted `.wasm` import section.
- **Checked `i32` narrowing on `wasm64_wasi`:** Standard `wasi_snapshot_preview1` represents guest pointers and byte counts as 32-bit `i32` values. On `wasm64_wasi`, adapters between 64-bit linear memory (`Address(64)`) and `wasi_snapshot_preview1` imports check that every address and length fits in `u32` before narrowing, returning an explicit error instead of silently truncating out-of-range offsets.
- **WASI Preview 2 (`wasm32_wasi_p2`):** Target implementations adapt portable services to Component Model interfaces (`wasi:cli/*`, `wasi:io/*`, `wasi:filesystem/*`, `wasi:clocks/*`) under `WasmCanonicalAbi`, passing typed resource handles (`input-stream`, `output-stream`, `descriptor`, `pollable`) across explicit component imports.
- **Freestanding zero-ambient-import policy (`wasm32_freestanding`, `wasm64_freestanding`):** Freestanding profiles supply no WASI environment and emit no ambient imports. Every external call must bind explicitly through `Build::bind_native` (`DllImport::WasmImport`) or a checked Omega provider; a freestanding module with no external imports emits an empty import section.
- **Linear-memory allocation (`memory.grow`):** Allocator backing on WebAssembly targets grows linear memory in 64 KiB pages via `memory.grow` inside explicit `allocation` and extent contracts, treating a `-1` result as explicit allocation failure without minting ambient heap authority.

Target admission on WebAssembly profiles admits portable concurrency and vector operations while refusing raw machine hardware:

- **Admitted portable features:** `WaitWake` / `AtomicWaitWake` (`memory.atomic.wait32`, `memory.atomic.wait64`, `memory.atomic.notify` when shared linear memory is enabled, or an explicit unsupported refusal when disabled) and portable `v128` SIMD (`source/library/system/simd`) lower through the WebAssembly backend without raw inline assembly.
- **Refused machine authority:** Wrong-target `asm` (such as x86-64 or AArch64 inline assembly) and all privileged hardware/interrupt services (`InterruptControl`, `InterruptEntry`, `PortIo`, `RootMemoryAccess`, `MachineControl`) reject at target admission on every WebAssembly profile.
