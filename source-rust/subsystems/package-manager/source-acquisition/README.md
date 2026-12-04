# Omega Package Source

This crate turns untrusted local or Git input into a read-only,
content-verified source tree. It owns source identity, bounded tree capture,
snapshot publication, caching, and resolved-source records.

Start at [source_acquisition.rs](source_acquisition.rs) to follow a source
through acquisition and verification.

```text
source-acquisition/
├── source_acquisition.rs          stable resolution entrance and public results
├── capture/        immutable source trees and per-invocation lookup across selected roots
├── selection.rs    inventory obligations and bounded member selection shared with Build
├── identity/       lineages, locators, immutable revisions, and digests
├── tree/           source-neutral tree model and bounded no-follow capture
│   ├── capture/       traversal policy and captured-entry observations
│   ├── filesystem.rs capability-relative filesystem primitives
│   └── identity.rs   canonical exact-tree identity
├── snapshot/       source-neutral construction, verification, and publication
├── custody/        locks, retained-tree validation, and cache publication
├── source_acquisition.rs session entrance: retain storage and select host Git once
├── storage.rs      retained root and lane directory custody
├── local/          local-source adapter and issued local observations
│   ├── recovery.rs     verified historical bytes from the existing snapshot cache
│   ├── staging.rs      proposed file edits with original live-source identity
│   └── snapshot/       shared captured-tree materialization
├── git/            Git transport adapter, object verification, and resolution
│   ├── request.rs      validate transport, locator, revision, and endpoint
│   ├── cache/          create, verify, repair, and invalidate retained stores
│   ├── executable/     freeze operator-selected Git before package input
│   ├── execution/      resolver executable path custody, phases and working roots
│   ├── git_command.rs  run bounded Git commands; owns policy and capture
│   ├── objects/        verify commit/tree/blob object graphs and identities
│   │   └── batch/         bounded transfer, exact protocol, and request custody
│   ├── resolution/     acquire, verify, materialize, and issue custody
│   ├── snapshot.rs     Git-specific verified tree materialization
│   └── workspace/      syntax-neutral workspace declaration exchange
├── observations/   direct resolved-source and retained-storage custody
├── limits.rs       compiler-owned acquisition ceilings
└── error.rs        fail-closed acquisition errors
```

Process execution, resource limits, and bounded duplex capture live in
[`bounded-process`](../../../foundation/bounded-process/README.md).
`git/git_command/git_command.rs` launches every Git process (ordinary calls,
blob batches, and exact-object probes): callers pass arguments and stream caps,
and it enforces command policy, launch counts, capture limits, and the shared
resolution budget. Batch callers interpret the protocol and own the cache. A
failed Git exit never counts as object absence.
[Git execution](git/execution/README.md) prepares the resolver executable,
phases, and working roots. Acquisition records no executable identity, command
history, platform-guarantee row, or fetch receipt. Successful Git resolution
returns the canonical lineage, requested revision, selected objects and written
content, read-only snapshot, and checked limits and storage counts. The package
manager owns declarations, graph reconciliation, review, and acceptance.
`SourceRelativePath` is a lexical path, not a workspace-member declaration.

New local snapshots live at an address derived from their origin and the content
digest stored in package locks, owned with its lock name by
`local/snapshot/address.rs`. Recovery looks up that address first and verifies
metadata, tree, origin, and stored records. Only a missing entry falls back to
the bounded legacy search by raw tree key; a corrupt entry fails even if a
legacy copy exists. Recovery returns historical source, never a fresh live
observation. Content identity and snapshot payload formats stay unchanged; the
new addresses and live-observation records have their own versions.

`source_resolver::SourceResolver` starts a session: it takes the private root,
finds host Git outside package-controlled directories, and creates and verifies
the storage lanes. The session keeps at most one Git executable and passes it
explicitly to Git acquisition; local resolution needs no Git. Root, lane, and
child-lane records hold only filesystem state and never choose or store an
executable.

The crate root exposes whole-session helpers. Callers that already hold a lane
use `git::resolution`, `local::operations`, `local::model`, and
`storage::RetainedStorageLane` directly. Those modules are intentionally public;
caching, process setup, object verification, and publication internals stay
private.

`local::operations::recover_cached_local_source_in_lane` fetches old bytes for a
known canonical local origin and accepted content digest. It tries the
origin/content address first, falls back to the bounded legacy metadata search
only when missing, and verifies the snapshot under its entry lock. It never
opens the live origin, so results do not prove the live source still matches. A
missing snapshot returns none and a corrupt matching tree fails; neither creates
an archive, index, or replacement baseline. The manager handles diagnostic
fallback and policy comparison when old source is unavailable.

`local::staging` replaces one regular file in a proposed snapshot after checking
its expected raw-byte BLAKE3 digest, leaving the live tree untouched while
keeping the original root and pre-edit source identity. The shared publisher
checks proposed bytes separately from unchanged live source; landing those exact
bytes yields the same source identity and can reuse the staged snapshot. Because
this is not a live resolution, callers still check concurrent edits and own file
transaction recovery. Excluded paths, symlinks, stale inputs, and proposals over
the source byte cap fail.

Capturing an editable local package skips `.git`, root `build/`, and root
`omega.lock` (case-insensitively in ASCII) because they are project control
files rather than source identity inputs. Same-named files deeper in the tree
remain ordinary source. Symlinks targeting skipped files fail so no snapshot
depends on omitted entries. Exact written trees, including Git snapshots, keep
and hash all lock files; verification never applies these skips to published
source.

Whole-root and named-member acquisition both accept a one-operation
`GitAcquisitionPin` via `from_pin_in_lane(s)`. Reuse checks the original
request, cache, commit, and root tree without refetching; missing or invalid
pinned caches fail. These pins prevent drift within one traversal and are not
persisted lock recovery.

`git::resolution::GitWorkspaceSession` separates verified tree reads from
package publication: `open` reads the root declaration, `open_members`
batch-reads requested member declarations, and the catalog's `materialize`
writes one chosen subtree. Repository metadata and declarations have separate
limits so unrelated files never consume the chosen package's entry or byte
budget. Across steps the session stays on one commit and tree even if another
operation advances the selector cache, re-verifying the cache and requested
content on each read. This supplies bytes only; it neither runs Build nor admits
packages.

The application Build path still captures the full root before named selection.
Adopting the staged resolver there needs a compiler-owned handoff from
declaration discovery to Product source that preserves one Build run, its input
list, negative observations, and the chosen tree—without treating
declaration-only bytes as complete or rerunning Build after widening.
Cathedral's allocator acquisition waits on that handoff, not on this API alone.

A failed transfer restores canonical repository config and keeps the cache only
if post-command checks pass, leaving earlier exact objects usable offline. A
cache missing `source.identity` entries is discarded and rebuilt only by a fresh
acquisition allowed to fetch, under the entry lock and cache limits. Offline
mode and one-operation pins never rebuild silently, and recorded revisions never
fall back to selector refreshes. See `git/cache/retry.rs`.

`git::resolution::resolve_git_source_at_revision_in_lane` takes recorded
`GitCommitId` and `GitTreeId` values for whole-root acquisition. `Offline` does
no network transfer or revision lookup; `AllowFetch` reuses cached objects first
and fetches one exact commit only after a bounded probe confirms it is absent.
Neither mode uses mutable refs or `FETCH_HEAD`. Cache metadata and returned
records keep the authored request while expected IDs decide content; new caches
use their object format without `ls-remote`.

A missing recorded commit or root tree returns a distinct error from bad output,
command failure, or invalid records, and offline absence leaves a healthy cache
intact. Present objects still undergo normal commit, tree, write, and snapshot
verification; recorded IDs alone never produce a valid record. Incomplete or
corrupt child objects fail without automatic repair. This function neither picks
workspace members nor rebuilds a lock's package graph.

`GitWorkspaceSession::open_at_revision` applies the same recorded commit and
root tree to a workspace member, verifying root and member declarations before
writing only the chosen member. The returned record separates the repository
root tree from the member tree, keeps the leading declarations, checks both
storage lanes, and excludes unrelated repository content. The manager still
interprets declarations and checks lock identity and graph completeness.

Workspace-member snapshots are stored under their repository acquisition and
tree ID so identical member bytes from different repositories get distinct
directories. That prefix stays outside package and content identity, preventing
deduplication from merging distinct package keys.

Dependencies flow one way: `local` and `git` adapters use `identity`, `tree`,
`snapshot`, `custody`, and `storage`, which never depend on either adapter, and
the adapters never import each other. This keeps transport details out of tree
identity and makes the source lifecycle easy to trace top down.

The [resolver security contract](../../../../wiki/spec/packages/resolver_security.md)
defines the trust and transport rules these modules enforce.
