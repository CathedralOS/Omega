# Build inputs, observations, and outputs

[Execution](execution.md) owns build admission and generated-source handoff;
[package acceptance](../packages/acceptance.md) owns the decisions retained in
`omega.lock`. Observations describe one execution, not a second admission policy.

## One admitted execution

A build uses the dependency resolutions and accepted build requirements recorded
in its lock. A mismatch rejects compilation; compilation cannot silently update
the lock or invent acceptance. Install/update owns changes to recorded decisions.

The root build selects the filesystem implementation and delegates scoped access.
Every downstream delegation may preserve or reduce that access, never enlarge
it. Selecting a dependency or importing a filesystem API supplies no authority.
If the root supplies a virtual filesystem, descendants use that filesystem;
unsupported operations reject rather than falling back to a real host provider.
The executor must possess the resources the root requests: a root declaration
cannot manufacture host authority either.

Execute each admitted build activation once. Check operations against its supplied
capabilities, account for resources, and validate completed outputs directly.
There is no operation-record playback, second execution for comparison, replay
codec, or replay-based release classification. Build acceptance does not promise
reproducibility or authenticate external input contents.

## Retained execution facts

Retain the selected activation, canonical input identity, attempted operations
and their actual results where needed for audit/accounting, the selected source
view, completed output obligations, and bounded diagnostics. Failed attempts
remain failures; an absent observation cannot manufacture success or authority.
These facts neither authorize another activation nor prove a shipped program's
runtime behavior.

Captured inputs remain immutable for the activation. Input identity binds their
exact bytes and admitted metadata, not a host pathname that can later change.
The [scoped execution contract](scoped_execution.md) defines input isolation,
delegation, and output reuse within a build. Retaining completed output bytes for
publication or reuse does not rerun the build.

## Complete output custody

After evaluator/provider teardown, inspect the quiescent sponsored Output tree
before deleting the session. Retain its complete canonical tree: sorted portable
UTF-8 relative paths, entry kinds, empty directories, ordinary/executable mode,
file lengths/content commitments, and self-contained relative symlink targets.
An empty tree has an explicit commitment.

Exclude host roots, timestamps, ownership, ACLs, ambient permissions, and inode or
hard-link topology from canonical tree identity. Validate namespace kinds,
extents, and sponsored usage; unknown objects, external links, inconsistent
custody, and exceeded provisions reject. Bind topology-independent unique-content
accounting alongside the tree commitment.

Materialization consumes retained complete content into an existing empty
destination and re-inspects exact paths, kinds, modes, targets, and bytes.
The compiler consumes the [source view selected by the plan](execution.md#generated-source-boundary).
The handoff records the producing context and commits to the view's logical
paths and exact contents. The next compilation reads that snapshot even if
the writer subsequently changes a disk file. A required artifact or host
export with the same filename has its own publication contract.

The executor enforces the granted input and output views for each Build, its
helpers, and any subprocess it launches. Disk-backed views must keep their
accesses within the grant throughout execution. The compiler reads the retained
output bytes. A deployment that needs protection from unrelated processes
with the invoking user's filesystem authority supplies that isolation on the host.
