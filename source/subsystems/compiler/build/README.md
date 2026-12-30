# Project builds

Start at the [hosted project runner](../../../application/project_build/project_build.omg).
It [loads the Build sources](../../../application/project_build/inputs/build_sources.omg)
and passes the selected stage to [prepare_build_sources](compiler_build.omg).
This operation installs the prelude and imports in the same selection used
by the compiler. The [root test](compiler_build_test.omg) covers admission
and the resulting selection.

1. [Manifest planning](manifest-planner/manifest_planner.omg) selects a build. [Admission](model/policy/admission.omg) and [contracts](model/contracts.omg) describe what it can request.
2. [Inputs](inputs) keep [source snapshots](inputs/source), [package selection](inputs/source) and [execution state](inputs/build_execution) separate. [Handoffs](inputs/build_handoffs.omg) check the owner of a captured result.
3. [Evaluation](evaluation) consumes the Build request. [Planning](planning) separates package review, source and product choices, and registered tests.
4. [Publication](publication/publication.omg) records the output. [Output directory handling](publication/output_directory.omg) owns filesystem decisions.

[Compiler](../README.md) · [Rust project builds](../../../../source-rust/subsystems/compiler/build/README.md)
