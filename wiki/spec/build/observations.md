# Build inputs, observations, and outputs

[Execution](execution.md) governs build admission and generated-source handoff;
[package acceptance](../packages/acceptance.md) governs decisions recorded in
`omega.lock`. Observations describe one run—they are not a second admission
policy.

## One admitted execution

Builds use dependency resolutions and accepted requirements from their lockfile.
Mismatches reject compilation; compilation never updates the lockfile or invents
acceptance. Only install and update change recorded decisions.

The root build picks the filesystem implementation and delegates scoped access.
Downstream delegation may keep or narrow access, never widen it. Selecting a
dependency or importing a filesystem API grants no authority. If the root
supplies a virtual filesystem, descendants use it; unsupported operations fail
instead of falling back to a real host provider. The executor must hold the
resources the root requests—root declarations cannot mint host authority.

The driver runs each admitted build activation once, checking operations against
its capabilities, accounting for resources, and validating completed outputs
directly. There is no operation playback, comparison rerun, replay codec, or
replay-based release classification. Build acceptance neither promises
reproducibility nor authenticates external inputs.

## Retained execution facts

Retain the selected activation, canonical input identity, attempted operations
and results needed for audit or accounting, selected source view, completed
output obligations, and bounded diagnostics. Failed attempts stay failures; an
absent observation never grants success or authority. These facts neither
authorize another activation nor prove a shipped program's runtime behavior.

Captured inputs stay immutable throughout the activation. Input identity binds
their exact bytes and admitted metadata, not a host pathname that may change
later. The [scoped execution contract](scoped_execution.md) defines input
isolation, delegation, and output reuse within a build. Publishing or reusing
retained output bytes does not rerun the build.

## Complete output custody

After evaluator and provider teardown, the driver inspects the quiescent
sponsored Output tree before deleting the session. It records the complete
canonical tree: sorted portable UTF-8 relative paths, entry kinds, empty
directories, ordinary or executable modes, file lengths and content commitments,
and self-contained relative symlink targets. An empty tree has an explicit
commitment.

Canonical tree identity excludes host roots, timestamps, ownership, ACLs,
ambient permissions, and inode or hard-link topology. The driver validates
namespace kinds, extents, and sponsored usage, rejecting unknown objects,
external links, inconsistent custody, or exceeded limits. It binds
topology-independent unique-content accounting alongside the tree commitment.

Materialization writes retained content into an existing empty destination and
re-checks exact paths, kinds, modes, targets, and bytes. The compiler reads the
[source view selected by the plan](execution.md#generated-source-boundary). That
handoff records the producing context and commits to the view's logical paths
and exact bytes, so the next compile reads that snapshot even if the writer
later edits a disk file. Required artifacts or host exports sharing that
filename follow their own publication contracts.

The executor enforces granted input and output views for each Build, its
helpers, and any subprocess it launches. Disk-backed views must stay within
their grant throughout execution; the compiler reads retained output bytes.
Deployments needing protection from unrelated processes sharing the invoking
user's filesystem rights must supply host isolation.
