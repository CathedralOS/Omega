# CLI test inputs

These are programs and project files for the [application](../../README.md).
The Rust test selects the command, supplies its arguments and checks the
result. Start with the behavior you are investigating.

| Behavior | Example input | Test owner |
| --- | --- | --- |
| Source analysis or cost | [Allocation](analyze/allocation) or [traversal](complexity/valid/traversal) | [Commands](../commands) under `source_analyze` or `source_complexity` in [Cargo.toml](../../Cargo.toml) |
| Build or package selection | [Build](build) and [package](packages) projects | [Build suites](../build) or [package commands](../commands/packages/main.rs) |
| Ownership across a call | [Returning a reference](ownership/run/runtime_element_reference_return) | [Ownership test](../language/ownership/runtime_element_reference_return.rs) |
| Saved programs | [Psi inputs](psi) | [Psi commands](../commands/psi) |
| Execution on a target | [x86-64](arch_x86_64) and [AArch64](arch_aarch64) | [Native](../native) or [runtime](../runtime) suites |

For a case name, search the Rust tests from the repository root. For example,
`git grep -n runtime_element_reference_return -- 'source-rust/application/tests/*.rs'`
leads back to the test module. Look up the module's test target in
[Cargo.toml](../../Cargo.toml) before running it.

For a compiler API test, start at the [compiler fixtures](../../../subsystems/compiler/tests/fixtures/README.md).
For a checker verdict, see the [lowered program fixtures](../../../subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/tests/fixtures/README.md).
