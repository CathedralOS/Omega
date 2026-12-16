# Project builds

Start at the [project driver](project-build/project_build.omg) or the
[hosted CLI caller](../../../application/project_build/project_build.omg).
[compiler_build.omg](compiler_build.omg) exposes admission, planning and
source-selection operations. [build.omg](build.omg) declares this package.

1. [Manifest planning](manifest-planner/manifest_planner.omg) selects a build. [Admission](model/admission.omg) and [contracts](model/contracts.omg) describe what it can request.
2. [Inputs](inputs) keep [source snapshots](inputs/source), [package selection](inputs/source) and [execution state](inputs/build_execution) separate. [Handoffs](inputs/build_handoffs.omg) check the owner of a captured result.
3. [Evaluation](evaluation) consumes the Build request. [Planning](planning) separates package review, source and product choices, and registered tests.
4. [Publication](publication/publication.omg) records the output. [Output directory handling](publication/output_directory.omg) owns filesystem decisions.

[Compiler](../README.md) · [Rust project builds](../../../../source-rust/subsystems/compiler/build/README.md)
