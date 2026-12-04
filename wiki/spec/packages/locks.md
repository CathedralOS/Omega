# Project locks

**Version 4 workflow.** The [staged package input contract](staged_inputs.md)
moves revision selection into ordinary source and removes implicit lock
discovery from the source-based Build path. This page specifies the existing
lock's duties during migration. The staged workflow instead derives bindings
from the [selections for this build](staged_inputs.md#binding-identity-and-admission)
and takes Build grants from the invocation.

A lock records retained project intent, not a certificate of package safety.
[Acceptance](acceptance.md) owns review and decision authority, and
[source selection](sources.md) owns resolution and immutable graph
construction. The lock is the sole acceptance record: a root grant in
`build.omg` accepts the root's own claims, and there is no second admissions
file.

## Retained state

A lock stores source-qualified package keys, explicit root role, immutable
commit/tree/content and member selections, source requests, requester-local
alias edges, compact normalized acceptance policy, accepted compilation inputs,
and explicit project decisions. For each package it records canonical rows for
admission-claim and external-realization callables, external executable
supplies, dangerous capabilities, supplied terminal permissions, and accepted
restricted build requests, scoped to their reviewed purpose, execution profile,
and product target where applicable. Every row keeps its full readable meaning,
not just a digest.

Component assumptions live in this same acceptance record, storing their
canonical assumption meaning, component/subject and verifier profile, and
accepted package occurrence and product target scope where applicable. A digest
commits to that record rather than acting as an independent approval language;
a changed or wrong-scope row cannot satisfy verification by keeping a friendly
name or diagnostic hash.
[Build attenuation](../build/component_publication.md#consumer-acceptance-and-build-attenuation)
may narrow one product's ceiling, but it cannot add a lock grant or require a
second copy of every approval. Root-grant rules stay separate from dependency
acceptance, and a dependency's own lock carries no authority for its consumer.

The critical service projection records the core catalog identity and
root-selected custom service identities under
[audit policy](review.md#critical-service-audit-policy), plus accepted findings
for those services. Policy selection stays separate from acceptance and
authority grants. The lock does not serialize every noncritical reach row or a
complete audit report; changing audit policy invalidates reuse of prior
acceptance.

Each accepted package occurrence also records a compiler input identity and its
semantic bindings: role, package owner, declaration path, normalized schema
digest, optional selected-provider-plan digest, and explicit terminal
permissions. These are compilation inputs, not a serialized full review or a
grant inferred from a package name. Purpose, checked target, and build
execution profile are exact occurrence coordinates; root, dependency, Product,
and Build acceptance are never interchangeable.

Historical version 4 locks could record an assumed binding between two
different requirement contracts. Current provider selection requires the chosen
implementation or a checked adapter to satisfy the caller-facing contract;
remove existing assumed-binding rows when migrating. See
[provider contracts and migration](../resources/native_borrows.md#provider-contracts-and-migration).

Version 4 restricted-build rows bind the exact package and permission meaning,
operation, logical resource scope, bounds, and applicable context. They record
the consuming project's explicit acceptance, never authority from a
dependency's lock. Fresh checked contracts reconstruct direct and transitive
requests at each use, and the comparison rules determine whether retained
acceptance still applies. Resolution-only updates cannot add or widen approval.
Unchanged accepted requests need no recurring approval, while source changes
stay visible in the audit.

Host resources and credentials come from the invocation separately. The lock
writer omits host credentials, machine-specific absolute grant paths, and
temporary host capabilities. Logical resource names are reviewable request
data, not permission to resolve arbitrary host paths. See
[restricted-build acceptance](acceptance.md#restricted-build-acceptance).

The lock omits the complete public API, ordinary checked callables,
selected-provider tables, representation snapshots, source-semantic dependency
graphs, and symbolic-demand snapshots. Explicit review, acceptance, and update
workflows derive those fresh from the candidate rather than compiling old
source. Ordinary compilation consumes accepted binding inputs once identities
match and skips reconstructing a full package review.

Alias edges carry explicit build/product purpose, and checked and accepted
sections bind the admitted execution profile and requested product target where
applicable. Identical source bytes allow reusing acquisition, not reusing host
build results or policy as product evidence. Every recovered edge must declare
its purpose; regenerate a lock missing that data by reviewing current
declarations. Each scope draws authority only from its own declared edges. See
[scoped execution](../build/scoped_execution.md#two-checked-contexts).

The lock uses bounded, deterministic, diffable text with explicit outer and
acceptance schema versions, loadable without an old checkout or compiler run.
The outer format is version 4, and every occurrence carries its accepted
compilation inputs. Compilation, review, and update all require current source
graph, acceptance, and decision formats. To replace an obsolete lock, archive
it and review current declarations as a fresh project before publication.
Unknown formats or unrecoverable baseline meaning reject with recovery
guidance; they never degrade into empty acceptance or an inferred migration.
Cache paths, proof certificates, native artifacts, replay transcripts, audit
receipts, and compiler-private handles do not belong in the lock. The
[lock codec](../../../source-rust/subsystems/package-manager/lockfile/README.md)
owns the exact framing and resource limits.

Projects normally commit the lock and trust whoever lands it. Loading checks
format, graph consistency, and acquired content against pins, not whether the
author reviewed carefully. Explicit review compares fresh findings against
retained policy. Ordinary compilation trusts current accepted inputs,
regenerating resolutions cannot invent approval, and native compilation needs
no second acceptance channel.

## Source and control state

Root `omega.lock` in a mutable local package is project control state and is
excluded from local source capture (including ASCII case variants) so
publishing policy cannot alter the source identity recorded inside it. Symlinks
into excluded root control files reject. Nested policy-named files stay
ordinary source, and materialized repository trees keep all their files,
including locks. Because the manager loads acceptance separately, this
exclusion never hides an edit to accepted policy.

## Exact target sections and locked use

One lock may share a target-independent immutable source closure across
independently accepted sections for explicitly requested targets, with no
support matrix or discovered `all` set. Sections record canonical semantic
target identity, not a CLI alias or temporary enum ordinal. One target's
acceptance cannot authorize another. Multi-target sharing follows
[configuration](../build/configuration.md#multi-target-compilation).

Locked compilation never refreshes a mutable selector. It may fetch missing
content at the recorded pin when allowed; offline absence leaves the graph
unchanged. Select a recorded target before fetching so a missing target section
fails without network access.

Under the owner ruling of 2026-10-03, ordinary compilation checks every
accepted occurrence's source identity and compiler input identity against the
lock—including the local root, with no exception for local edits. On a match,
it consumes the occurrence's accepted bindings without package-review discovery
or bound passes. On a mismatch, it rejects, names the package, and points to
`omega packages update`; compilation neither audits inline nor silently renews
acceptance. Dependency product checking follows the modules named by the
consumer's `use` items and their transitive imports, not each dependency's
package root.

An absent lock allows development compilation through the same checked package
route, including native builds and `omega run`, but provides no accepted
semantic bindings, restricted-build grants, or receiver permissions, and starts
no review or lock creation. Dependencies needing those inputs still require
explicit acceptance. An unreadable lock, missing target section, or stale
accepted input never falls back to unlocked compilation.

The compiler input identity combines the compiler's embedded build-input digest
with the selected toolchain library content. It is an invalidation key, not
proof of a trusted compiler, host, or audit; changing it requires explicit
review even when source pins are unchanged.

During review, compare complete risk-row meanings rather than hashes alone.
Changed risk meaning, source replacements, and root-role changes go through the
ordinary decision workflow. Rebuildable API or representation changes alone
require no new approval decision, though their source edits still need review
before renewing the accepted source identity. Source changes stay visible audit
recommendations even when permission meaning is unchanged.
