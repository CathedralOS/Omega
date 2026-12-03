# Package source selection

[Staged package inputs](staged_inputs.md) defines the driver handoff.
The Git and local sections below describe source verification and custody shared
with the bundled resolver library. References to locked selection and updates
describe version 4. In the source-based workflow an ordinary Git declaration
selects the commit and can carry a separate update reference.

[Build declarations](../build/declarations.md) define package keys and
interpreted dependency requests. [Acceptance](acceptance.md) is separate from
source resolution. A resolver supplies immutable source custody, not approval of
the package or certification of anything compiled from it.

The coordinator resolves a Build's caller-supplied package bindings before
that Build enters. While running, the Build can request product libraries with
`Build::dependency`. The coordinator may begin acquiring each immutable
source once its context is fixed. It reviews, checks and admits each child
Build against its own inputs before entry. Imports never create graph edges.

Product requests remain target-independent and can depend on Build computation.
The product graph closes when all activations return and outstanding requests
join. Review and realization retain purpose, execution profile and product
target under [scoped build execution](../build/scoped_execution.md#two-checked-contexts).

## Requester-local graph

A dependency declares its own canonical snake_case package name. Default aliases
preserve that spelling. The caller supplies a Build binding under the alias
its source imports. A product dependency description may select an alias before
registration. Each scope rejects duplicate aliases and resolves names within
that scope. An ancestor can configure a child's inputs, but cannot rewrite
the declarations or imports inside the package.

Package coordination incrementally constructs requester-local,
purpose-qualified aliases to opaque package keys and canonical source roots.
The resolver coalesces requests for the same key and exact resolution as they
arrive. Before installing a requested Build-scoped provider slot, and again at
final join, the coordinator rejects conflicting resolutions and cycles. Repeated edges must
point to the same node. A diamond through two libraries to the same system therefore
has one system owner, not two copied declarations. Checked build instances may
still differ by host/product context or target. Those instances do not rename
the package's declarations. Product compilation receives only the final closed,
validated graph.

The standalone compiler handoff serializes this same canonical source-lineage
structure and uses the same package-key identity algorithm. Local aliases and
exact source resolutions remain separate; the request does not introduce a
second origin identity. See the
[shared package identity contract](../build/compiler_request.md#shared-package-identity)
for the encoding obligation and pre-release format policy.

After final graph closure, coordination establishes
[anonymous root identities](../build/declarations.md#default-builds-and-anonymous-owner-identity),
working dependency-first over exact source inputs without compiling product
outputs or consulting a historical build catalog. An invocation-private Build
activation identity never substitutes for that owner. Compilation carries final
owners forward; it does not rediscover them from paths, import spelling or
missing package fields. Import discovery does not combine package-authored
dependency requests. Paths route source loading; they are not nominal identity.
Orchestration re-roots each package at exactly its transitive subgraph in the
applicable context and compiles product prerequisites first. Acquisition may
share exact source custody; that does not merge checked host and product
instances or make a helper's own build dependencies its library imports.

The Rust focused-file compatibility entrance resolves root-relative and
toolchain imports only; package aliases require the validated package-aware
entrance. This is an implementation limitation, not permission to drop owners
or a separate language rule for roots without build files. Converge it on the
same default-build graph preparation and compiler handoff. It is not the
standalone compiler's sealed request protocol.

## Git acquisition and member selection

Acquisition selects a repository and revision. Package selection separately
normalizes to `Root` or `Named(PackageName)` and does not enter `SourceIdentity`.
Several members at one revision therefore share one verified fetch/tree.
Named selection uses only members emitted by the verified root's admitted Build
activation and requires exactly one matching package declaration. The selected member path
remains navigation/replay custody and the base for relative dependencies, not
package-key identity.

The resolver owns a syntax-neutral verified-tree session. The Omega-aware
planner supplies bounded member paths after reading the exact root declaration;
the resolver batch-opens their exact declarations and publishes only the
selected subtree. Retain declaration bytes outside that subtree for replay.
All selections in one closure share the same pinned commit/root tree, including
symbolic revisions; do not observe a moving branch separately for each member.

The [resolver security contract](resolver_security.md)
owns locator validation, host-routed Git/SSH, frozen operator-selected Git,
containment, resource controls, and immutable snapshot publication. Host routing
does not change authored lineage. Known adapters may establish namespace
equivalence; generic Git lineage retains transport, user, host, port, path-case,
and suffix distinctions until equivalence is established.

Locks and review consume canonical lineage, exact selected commit/tree/content,
member projection, and immutable snapshot custody, not a fetching-process
receipt. Host credentials never become package authority. Stronger host
sandboxing is deployment policy, not source evidence.

## Local source capture

A mutable local package root captures under a package policy that omits
non-source reservations from its rows and identity. Every `.git` member is
omitted at any depth; version-control internals are never package source. At
the root only, the build output directory and the project control files named
in [locks](locks.md#source-and-control-state) are omitted as well. Nested
directories of those names, and nested control-named files, remain ordinary
source.

Compare directory membership over the names eligible for capture. For example,
another build can create the excluded output directory while this build reads
its sources. If only excluded entries change, capture succeeds with the same
source identity. A change to a selected file, its directory identity, or the
included membership of an enumerated directory still rejects when detected.
Symlink targets must resolve inside the root; under the
package policy a target carrying any `.git` component, entering a root control
file, or entering the root build output rejects rather than smuggling omitted
state back into the source.

Resolver-owned materializations — published Git trees and stored local
snapshots — capture exactly what was published, retaining every row including
locks and build output that a mutable root would omit.

An ordinary local compilation retains this capture in memory for the invocation
instead of publishing a persistent root copy. Its root path is routing data:
declaration projection, source existence, contained import links and file reads
all use the captured namespace. Build source metadata and scoped inventories
derive from those same bytes; Build never follows captured links. Transaction
and foreign-review snapshots retain their independent persistence requirements.

## Reconciliation and updates

Resolution does not perform semantic-version solving. Requests for one key
that select the same immutable instance deduplicate despite different authored
selectors. Different resolutions reject with all conflicting dependency paths;
there is no guessed compatibility relation. Multiple simultaneous instances per
key are unsupported: they would require instance identity throughout types,
conformances, providers, and evidence, not just another alias. This is the
intended policy, not a gap: a program is one coordinated closure whose every
dependency revision its owner has reviewed and accepted, so two libraries that
privately pin conflicting revisions of a third are reconciled by that owner at
update. Subsystems whose internals genuinely never meet separate as
[components](../build/component_publication.md#selection-and-component-closure),
each with its own closure, where duplicable immutable dependencies may be
copied and interoperation crosses a component contract.

Selective updates preserve pins for unchanged Git locator/revision requests.
Changing an alias or member selection does not refresh the repository. New or
changed requests resolve normally and reconcile with the complete graph.
Selecting a package for update refreshes its repository lineage, not unrelated
transitive repositories. Reachable workspace members and relative Path edges
move together at one revision; this does not add unused members.

Missing preserved content either fails offline or is acquired at the exact
recorded commit, never replaced by a newer selector result. Whole-invocation
offline policy overrides that fetch permission and rejects every new/refreshed
Git request, including transitive discoveries. Local roots remain editable;
local-only graphs need no lock. Resume uses exact proposal pins. Missing old
source restricts source diagnostics, not comparison with the accepted baseline.

Offline policy changes acquisition, not compilation, scoped build outputs,
project decisions, or publication recovery; it is not runtime containment.
The [resolution owner](../../../source-rust/subsystems/package-manager/dependencies/README.md)
maps these rules to pin and acquisition APIs.
