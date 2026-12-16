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

1. [Construct requests](subject-requests-and-construction/root_and_dependency_requests.omg)
   and inspect the [Git pin policy](subject-validation-and-pins/git_pin_policy.omg).
2. Check [Build source acquisition](build-source-acquisition/build_source_acquisition.omg)
   and [workspace membership](workspace-acquisition-and-transaction/workspace_acquisition_and_transaction.omg).
3. [Reconcile requests](graph-reconcile/reconcile.omg), then check
   [closure and reachability](graph-closure/closure_and_pins.omg).

For a saved resolution, use [text framing](subject-text-framing/text_framing.omg)
to read the record and [subject encoding](subject-encoding/framing_and_source.omg)
to follow its encoded identity. [Catalog validation](catalog-and-accepted/catalog_validation.omg)
and [locked request admission](catalog-and-accepted/accepted_source_admission.omg)
check different parts of that record.

## What may the compiler see?

[Compiler inputs](compiler-input-and-build-resolution/compiler_input_and_build_resolution.omg)
determine which edges are visible in a scope. For a host package, see
[host lock checks](reviewed-host-packages/reviewed_host_packages.omg).
For changes that need review or publication, return to the
[package manager](../README.md).
