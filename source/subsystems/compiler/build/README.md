# Project builds

Start at the [hosted project runner](../../../application/project_build/project_build.omg).
It [loads the Build sources](../../../application/project_build/inputs/build_sources.omg)
and passes the selected stage to [prepare_build_sources](compiler_build.omg).
This operation installs the prelude and imports in the same selection used
by the compiler. The [root test](compiler_build_test.omg) covers admission
and the resulting selection.

1. [Manifest planning](manifest-planner/manifest_planner.omg) selects the Build stage and plans the package graph. [Build contracts](model/contracts.omg) define how to measure usage and enforce limits.
2. [Source snapshots](inputs/source/source-snapshot), [package selection](inputs/package/selection-and-generated) and [execution inputs](inputs/build_execution/build-execution-inputs) supply the selected stage. [Handoff checks](inputs/build_handoffs.omg) validate captured results.
3. The [host](evaluation/host/requests/registrations.omg) issues and looks up registrations. Follow [package review](planning/package-review/README.md) for policy checks and [registered tests](planning/registered_tests.omg) for native and Psi comparisons.
4. [Output records](publication/output.omg) describe the published product. [Output directory handling](publication/output_directory.omg) owns filesystem decisions.

[Compiler](../README.md) · [Rust project builds](../../../../source-rust/subsystems/compiler/build/README.md)
