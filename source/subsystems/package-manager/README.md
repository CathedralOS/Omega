# Package manager

The [packages command](../../application/commands/packages/packages.omg)
reports results from [driver.omg](driver/driver.omg). Start there for
`inspect_lockfile_v4`, `reconcile_and_validate_graph` or
`check_source_audit_request`. For a build invocation, start at
[staged entry](driver/staged_entry.omg).

For dependency requests, Git pins and compiler visibility, follow the
[resolution guide](dependencies/README.md).

| Task | First decision | Next step |
| --- | --- | --- |
| Prepare a project | [Workspace paths](dependencies/workspace-path-and-acceptance) | [Staged entry](driver/staged_entry.omg) |
| Change a dependency | [Read declarations](dependencies/declarations-projection) and [edit](dependencies/declarations-edit) | [Graph reconciliation](dependencies/graph-reconcile) |
| Acquire sources | [Select an input](source-acquisition/selection.omg) | [Local capture](source-acquisition/local), [Git resolution](source-acquisition/git/resolution) or [storage](source-acquisition/storage) |
| Read a lockfile | [Roster](lockfile/roster/occurrence_roster.omg) | [Decisions](lockfile/decisions) and [acceptance](lockfile/target-and-acceptance) |
| Select reviewed host packages | [Recover and select a lock target](lockfile/lockfile.omg) | [Check its providers and native receipts](../../application/saved_program/host_packages/providers.omg) |
| Review a proposed change | [Compare lockfiles](driver/review/upgrade_compare.omg) and [validate evidence](review/evidence/validation) | [Recover decisions](review/decision/document/document.omg) |
| Publish a change | [Plan a transaction](transaction/planning_selection.omg) | [Validate the proposal](transaction/proposal_validation.omg) and [publish](lockfile/publication-transaction) |

[Hosted CLI](../../application/README.md) · [Rust package manager](../../../source-rust/subsystems/package-manager/README.md)
