# Interpreter

The [run command](../../application/commands/run/run.omg) chooses between
source and saved Psi. Start in [engine.omg](engine.omg) at
`execute_compilation` for source or `execute_artifact` for a saved program.
For a trusted manifest, follow `verify_trusted_manifest` before execution.

The engine lends a buffer to the [artifact inspector](../compiler/psi/artifact/codec/inspection/module_inspection.omg).
The inspector decodes the published entry and returns a module summary.
Execution charges work against the [portable meter](../compiler/psi/semantics/work/meter.omg).

| During execution | Follow |
| --- | --- |
| Enter a block, make a call or return | [Execution](instructions/execution) |
| Read a value or construct a record | [Values](instructions/values.omg) and [structural operations](instructions/structural) |
| Check storage and bounds | [Storage](memory/storage.omg) and [initial contents](memory/initial_contents.omg) |
| Cross a host boundary | [Boundary checks](boundaries.omg), [host imports](host/host-imports/host_imports_dispatch.omg) and [numeric imports](numeric-imports) |

[Embedding](embedding) supplies the surrounding instance.
[Package plan](build.omg) · [Rust interpreter](../../../source-rust/subsystems/interpreter/README.md)
