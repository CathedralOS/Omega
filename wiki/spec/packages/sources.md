# Package source selection

[Staged package inputs](staged_inputs.md) defines the driver handoff. The Git
and local sections below specify source verification and custody shared with
the bundled resolver library. Locked selection and updates refer to version 4;
in the source-based workflow, an ordinary Git declaration pins the commit and
may carry a separate update reference.

[Build declarations](../build/declarations.md) defines package keys and
interpreted dependency requests, while [acceptance](acceptance.md) is separate
from source resolution. A resolver supplies immutable source custody—not
approval of a package or certification of anything compiled from it.

The coordinator resolves a Build's caller-supplied package bindings before that
Build runs. During execution, Build may request product libraries via
`Build::dependency`, and the coordinator may start fetching each immutable
source once its context is fixed. It reviews, checks, and admits each child
Build against its own inputs before entry. Source imports never create graph
edges.

Product requests are target-independent and may depend on Build computation.
The product graph closes once all activations return and pending requests join.
Review and realization preserve purpose, execution profile, and product target
under [scoped build execution](../build/scoped_execution.md#two-checked-contexts).

## Requester-local graph

Each dependency declares its own canonical snake_case package name, which
default aliases preserve. Callers pass Build bindings under the alias their
source imports, and a product dependency description may pick an alias before
registration. Each scope rejects duplicate aliases and resolves names locally.
An ancestor can configure a child's inputs, never rewrite declarations or
imports inside that package.

Package coordination incrementally maps requester-local, purpose-qualified
aliases to opaque package keys and canonical source roots, coalescing requests
for the same key and exact resolution as they arrive. Before installing a
Build-scoped provider slot—and again at final join—the coordinator rejects
conflicting resolutions and cycles. Repeated edges must point to the same node,
so a diamond through two libraries to the same system shares one system owner
rather than duplicating declarations. Checked build instances may still differ
by host/product context or target without renaming the package's declarations.
Product compilation receives only the final closed, validated graph.

The standalone compiler handoff serializes this same canonical source-lineage
structure using the same package-key identity algorithm. Local aliases and
exact source resolutions stay separate, with no second origin identity. See
[shared package identity contract](../build/compiler_request.md#shared-package-identity)
for the encoding rules and pre-release format policy.

After final graph closure, coordination computes
[anonymous root identities](../build/declarations.md#default-builds-and-anonymous-owner-identity)
dependency-first over exact source inputs, without compiling product outputs or
consulting a historical build catalog. An invocation-private Build activation
identity never substitutes for that owner. Compilation carries final owners
forward instead of rediscovering them from paths, import spelling, or missing
package fields. Import discovery never combines package-authored dependency
requests; paths route source loading and are not nominal identity.
Orchestration re-roots each package at its exact transitive subgraph in the
applicable context and compiles product prerequisites first. Acquisition may
share source custody without merging checked host and product instances or
turning a helper's build dependencies into its library imports.

The Rust focused-file compatibility entrance resolves only root-relative and
toolchain imports; package aliases require the validated package-aware
entrance. That is an implementation limit, not permission to drop owners or a
separate language rule for roots without build files. Converge it on the same
default-build graph preparation and compiler handoff; it is not the standalone
compiler's sealed request protocol.

## Git acquisition and member selection

Acquisition selects a repository and revision. Package selection normalizes
separately to `Root` or `Named(PackageName)` and stays out of `SourceIdentity`,
so multiple members at one revision share one verified fetch and tree. Named
selection uses only members emitted by the verified root's admitted Build
activation and requires exactly one matching package declaration. The member
path stays navigation/replay custody and the base for relative dependencies,
never package-key identity.

The resolver owns a syntax-neutral verified-tree session. After reading the
root declaration, the Omega-aware planner supplies bounded member paths; the
resolver batch-opens their exact declarations, publishes only the selected
subtree, and retains declaration bytes outside that subtree for replay. All
selections in one closure share the same pinned commit and root tree—even for
symbolic revisions—so a moving branch is never observed separately per member.

The [resolver security contract](resolver_security.md) governs locator
validation, host-routed Git/SSH, frozen operator-selected Git, containment,
resource controls, and immutable snapshot publication. Host routing never
changes authored lineage. Known adapters may prove namespace equivalence, while
generic Git lineage keeps transport, user, host, port, path-case, and suffix
distinctions until equivalence is proved.

Locks and review consume canonical lineage, selected commit/tree/content,
member projection, and immutable snapshot custody—not a fetching-process
receipt. Host credentials never become package authority, and stronger host
sandboxing is deployment policy rather than source evidence.

## Local source capture

A mutable local package root captures under a package policy that excludes
non-source reservations from its rows and identity. Every `.git` member is
omitted at any depth because VCS internals are never package source. At the
root only, the build output directory and the project control files listed in
[locks](locks.md#source-and-control-state) are omitted too; nested directories
of those names and nested control-named files stay ordinary source.

Compare directory membership over eligible names only. For instance, if another
build creates the excluded output directory while this build reads its sources,
capture succeeds with the same source identity. Any detected change to a
selected file, its directory identity, or the included names in an enumerated
directory still rejects. Symlinks must resolve inside the root; under the
package policy, a target carrying any `.git` component or entering a root
control file or root build output rejects instead of smuggling omitted state
into source.

Resolver-owned materializations—published Git trees and stored local
snapshots—capture everything published, including locks and build output that a
mutable root would omit.

Ordinary local compilation keeps this capture in memory for the invocation
rather than writing a persistent root copy. Its root path is routing data:
declaration projection, source existence, contained import links, and file
reads all read the captured namespace. Build source metadata and scoped
inventories derive from those same bytes, and Build never follows captured
links. Transaction and foreign-review snapshots keep their separate persistence
requirements.

## Reconciliation and updates

Resolution does no semantic-version solving. Requests for the same key that
resolve to the same immutable instance deduplicate even with different authored
selectors. Conflicting resolutions reject with all conflicting dependency
paths; there is no guessed compatibility relation. Multiple simultaneous
instances per key are unsupported because they would require instance identity
across types, conformances, providers, and evidence, not just another alias.
This is intentional: a program is one coordinated closure whose dependency
revisions the owner has reviewed and accepted, so the owner reconciles two
libraries pinning conflicting revisions of a third at update time. Subsystems
whose internals never meet separate as
[components](../build/component_publication.md#selection-and-component-closure),
each with its own closure where immutable dependencies may be duplicated and
interoperation crosses a component contract.

Selective updates keep pins for unchanged Git locator/revision requests;
changing an alias or member selection does not refresh the repository. New or
changed requests resolve normally and reconcile against the full graph.
Updating a package refreshes its repository lineage rather than unrelated
transitive repositories. Reachable workspace members and relative Path edges
move together at one revision without adding unused members.

Missing preserved content either fails offline or fetches at the exact recorded
commit—never a newer selector result. A whole-invocation offline policy
overrides that fetch permission and rejects every new or refreshed Git request,
including transitive ones. Local roots stay editable, local-only graphs need no
lock, and resume uses exact proposal pins. Missing old source limits source
diagnostics, not comparison with the accepted baseline.

Offline policy changes acquisition only—not compilation, scoped build outputs,
project decisions, or publication recovery—and is not runtime containment. The
[resolution owner](../../../source-rust/subsystems/package-manager/dependencies/README.md)
maps these rules to pin and acquisition APIs.
