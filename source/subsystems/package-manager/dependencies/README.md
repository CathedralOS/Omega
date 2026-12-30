# Package resolution

From the [package driver](../driver/driver.omg), follow a request to a
source graph, then to the inputs visible to the compiler. The
[Rust resolver](../../../../source-rust/subsystems/package-manager/dependencies/README.md) starts with project preparation.

## Which dependency did the project request?

Read [declaration projection](declarations-projection/projection_and_policy.omg)
to interpret a declaration. For a proposed edit, follow
[package identity](declarations-edit/identity.omg) and
[rendering](declarations-edit/rendering_and_layout.omg).
[Workspace paths](workspace-path-and-acceptance/workspace_path_and_acceptance.omg)
tie a member to its accepted state.

## Which sources belong in the graph?

1. The [source policy](../driver/planning/source_policy.omg) checks source
   locators and workspace paths. [Git pin policy](subject-validation-and-pins/git_pin_policy.omg)
   checks revisions and pins.
2. [Graph reconciliation](graph-reconcile/reconcile.omg) checks aliases,
   detects cycles and traces paths to dependencies.
3. The [accepted graph](../driver/planning/accepted_graph.omg) selects
   packages for an update and checks the keys when an update resumes.

For a saved resolution, [recover and verify the source graph](subject-text-framing/source_closure_wire.omg),
then follow [subject encoding](subject-encoding/framing_and_source.omg) and
[locked request admission](catalog-and-accepted/accepted_source_admission.omg).

## How does the compiler select reviewed host packages?

[Host lock checks](reviewed-host-packages/reviewed_host_packages.omg) verify the
pin and root role. The [host package loader](../../../application/saved_program/host_packages/providers.omg)
checks providers and native receipts. For review and publication, return to the
[package manager](../README.md).
