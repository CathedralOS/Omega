# Inspecting logical work

A short call inside a traversal can hide another traversal. The opt-in
`omega source complexity` report follows the selected entry in published Psi
so developers can see which calls multiply work. It has no role in checking,
optimization, admission or execution.

## Evidence available after publication

- The CLI can request the default entry with `CompileRequest::Psi` or a
  particular machine with `compiler::inspect`. Both publish a canonical
  artifact. Only its immutable `semantic_module()` is needed here.
- `TerminalModule::machine`, `TerminalMachine::block`, operation and edge IDs
  identify the exact executable subject. `module_invocation()` supplies direct
  targets and arguments. Terminator successors carry block arguments and
  edge-specific cleanup. `TerminalAffineCleanupAction::invoked_machine`
  identifies executable destructors. A provider candidate is no selection.
- `MachineContract` retains scalar declarations and requires propositions.
  The executable graph retains constants, comparisons, arithmetic and
  parameter transfers. `TerminalRankedScc::Natural` describes descent.
  There is no general published iteration count or maximum work summary.
  Missing extent bounds cannot be filled from a run.
- `WorkSchedule::CURRENT` prices operations and taken edges. The interpreter
  records `WorkUsage` under that schedule. Debug spans are optional and
  runtime scalar declarations have IDs, types and qualifications, without
  source parameter names. Keep machine-local IDs in attribution.
