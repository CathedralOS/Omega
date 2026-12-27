# Interpreter

A native application can call [contained::run](contained.omg) to run a saved
program with a target, Psi load limits and a positive work budget. The host
keeps the bytes for the duration of the call. The interpreter sizes decoding
scratch from the artifact and creates a fresh instance without arguments,
provider bindings or a trusted manifest. The first event ends the call,
including any service request. The result carries the current machine and
block IDs, both zero when no frame is active. The interpreter releases all
guest storage before returning. Allocation failure has its own result.

The [run command](../../application/commands/run/run.omg) chooses between
source and saved Psi. Start in [engine.omg](engine.omg) at
`execute_compilation` for source or `execute_artifact` for a saved program.
The run command captures guest arguments once for a Linux CLI entry.
Source compilation selects the entry during publication. For saved Psi,
`execute_artifact` checks the requested trust policy and selects the target
contract. Its schema application determines whether to supply the shared
argument list, including when the list is empty. Both routes use the same
entry initialization and validate the same parameter shape.

For a standalone process exit, [provider installation](installed_providers.omg)
joins the selected target to the checked provider body. The interpreter calls
that body with the original signed status. Its hosted primitive completes the
public requirement in this guest's process domain. The [interpreter state](memory/storage.omg)
keeps the public call site and status through the transfer, rejects a changed
status or a second completion, and retires the grants on the next launch.
Record calls and test callbacks receive no implicit exit authority.

[Block bindings](instructions/execution/block-bindings/arrival_memberships.omg)
look up qualification changes in the admitted catalog by machine, edge, and
argument position. The interpreter checks the source while evaluating the
argument and the destination when entering the block. That distinction matters
when an edge has cleanup calls. A returned record uses the memberships on
the caller's result declaration, including after cleanup.

The engine lends a buffer to the [artifact inspector](../compiler/psi/artifact/codec/inspection/module_inspection.omg).
The [run command](../../application/commands/run/run.omg) and
[Build receiver](../../application/project_build/entry/activation/receiver_inputs.omg)
each allocate one `EntryMetadataBuffer` and reuse it for the initial check
and execution. Only `read_for_execution` opens the buffer to decode the
published entry. The engine receives a module summary.
Execution charges work against the [portable meter](../compiler/psi/semantics/work/meter.omg).

[Selected replies](record_requests.omg) distinguish an opaque identity, supplied record fields and a [fresh mutable loan](memory/resident_results.omg). A loan requires a single ticket and the exact next root release. Resume verifies the artifact, sites, serial, frame cursor and meter before establishing the zeroed record. The release charges the same meter and revokes the result place before execution continues.

| During execution | Follow |
| --- | --- |
| Enter a block, make a call or return | [Execution](instructions/execution) |
| Read a value or construct a record | [Values](instructions/values.omg) and [structural operations](instructions/structural) |
| Check storage and bounds | [Storage](memory/storage.omg) and [initial contents](memory/initial_contents.omg) |
| Cross a host boundary | [Boundary checks](boundaries.omg), [host imports](host/host-imports/host_imports_dispatch.omg) and [numeric imports](numeric-imports) |

[Embedding](embedding) supplies the surrounding instance.
[Package plan](build.omg) · [Rust interpreter](../../../source-rust/subsystems/interpreter/README.md)
