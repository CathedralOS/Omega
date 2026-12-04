# Source resolver security

This contract governs package source acquisition, not package acceptance or
language syntax. [Source selection](sources.md) owns graph identity and member
selection; [acceptance](acceptance.md) owns project decisions.

Implementation entrances and host mechanisms live in
[source acquisition](../../../source-rust/subsystems/package-manager/source-acquisition/README.md)
and [resolver execution](../../../source-rust/subsystems/package-manager/source-acquisition/git/execution/README.md).

## Trust boundary

The resolver is trusted application code running with the invoking user's host
authority. Git, HTTPS, and SSH authentication use that user's host tooling and
credentials. Omega does not claim to strip ambient authority from a desktop OS,
protect against another hostile process running as the same user, or repair a
compromised Git, SSH, kernel, credential store, or OS.

Downloaded source lies outside the trust boundary. It gets none of the
resolver's process, transport, cache, environment, credential, project, review,
or lock authority. Resolution executes no code from the fetched repository, and
compilation reads a resolver-published snapshot rather than a live working tree
or a helper's claim.

## Threats Omega owns

The resolver must:

- validate source locators and reject credential-bearing locator forms;
- block source-controlled protocol, redirect, hook, filter, submodule, and
  repository-configuration substitution during a fetch;
- bind the requested locator and revision to the resolved commit, root tree,
  selected workspace member, and materialized content;
- reject malformed Git objects, path escapes, unsafe links, unsupported
  filesystem objects, and trees exceeding compiler-owned entry, byte, or depth
  limits;
- keep resolver credentials, environment, and transport handles out of fetched
  source and `build.omg`;
- bound captured helper output, command duration, command count, accepted
  source/cache size, and any uniform process resources the host backend can
  honestly enforce; and
- record the requested lineage, commit/tree/content, immutable snapshot
  identity, and concrete limits behind each successful result.

Transport credentials stay with the host's authentication tools. The resolver
must keep them out of source records, `omega.lock`, logs, review evidence, and
Build inputs. A caller who puts a secret inside source bytes makes those bytes
readable within the granted source view.

A control belongs in the universal resolver contract only if it validates
package-derived material, directly enforces a concrete resource or lifecycle
property, or stops package-controlled input from steering an operator-privileged
Omega decision. A control that only emits a self-issued statement about the host
executor does not qualify.

## Transport and credentials

Public requests allow HTTPS, SSH URLs, and SCP-like SSH locators. Host
`insteadOf` config may route between HTTPS and SSH because both are admitted
production transports. HTTP, unauthenticated `git://`, `file`, `ext`, redirects
outside the requested repository policy, hooks, submodule fetches, and
credential-bearing locators reject. The test-only local-repository adapter is
not a production transport.

HTTPS and SSH use the invoking environment's system authentication facilities—an
operational input, not package identity or authority granted by the dependency.
An SSH server receives the ordinary SSH proof of possession; the private key is
never serialized into Omega evidence or exposed to package source. A missing,
rejected, or unusable credential fails the fetch normally.

Omega locks down the command surface it owns: protocols and redirects are
closed, and hooks, checkout filters, and submodules are disabled. User and
system Git/SSH config and the invoking environment remain host inputs so
credential helpers, agents, identity files, known-host policy, transport
programs, and proxies work normally without becoming package identity or
authority. Omega does not override the host's `StrictHostKeyChecking` policy;
because resolution is noninteractive, a policy requiring a prompt fails normally
unless the host is already known or configured for noninteractive acceptance.
Platform or CI integrations may add stronger credential isolation as optional
host policy, not a prerequisite for resolution.

## Primary Git selection and consistency

Selecting primary Git is an operator input, not package authority. The host may
pass one explicit absolute executable path; otherwise the resolver snapshots
`PATH` before reading any package-controlled input and resolves one executable
from that snapshot. That path is made absolute once and used for every primary
Git launch in the resolution—the resolver never repeats a bare-name lookup from
a repository, workspace, build-output, quarantine, or cache directory.

Automatic lookup searches only absolute `PATH` entries. Empty or relative
entries, implicit current-directory searches, and candidates inside a
package-controlled workspace, source, build-output, quarantine, or resolver
cache root reject. On Windows, automatic discovery selects a directly executable
`git.exe`. A `.bat` or `.cmd` wrapper decodes arguments nonstandardly while
package-controlled locator bytes reach Git's argument vector, so it needs a
separate safe invocation contract rather than automatic discovery. An explicit
operator path never makes a package-controlled wrapper safe.

Hard-coded platform candidate lists are not a fallback. Ownership, Unix mode,
set-id state, ACL shape, and content hashes neither establish host trust nor act
as source-admission rules. A managed executable link may resolve normally
without establishing trust. Basic existence, regular-file, and launchability
checks still apply when building an invocation; host or CI policy owns selecting
and protecting the Git installation.

The chosen absolute path is an invocation fact, not execution attestation. It
enters neither immutable source identity, `PackageKey`, nor lock-source meaning.
Dependency declarations, fetched repositories, package source, and `build.omg`
cannot pick or change the primary executable. Executable hashes, metadata drift
checkpoints, and canonical executable provenance are not source-admission
inputs: the verified source result already captures every executor difference
relevant to source custody.

The source-resolver storage session owns this frozen selection. Its operator
constructors accept an explicit executable and controlled-root exclusions, while
its automatic constructor snapshots `PATH` once. Git source and workspace-member
lanes inherit that selection so acquisition never re-reads ambient search state
after package declarations begin.

## Host-routed network transport

Network discovery and fetch run the chosen system Git with the invoking user's
ordinary descendant-execution, filesystem, credential, and network authority.
The universal path does not force an Omega proxy or SSH command, pre-enumerate
host transport/helper executables, or confine helper-specific state paths. Git
config may invoke includes, shell commands, helper protocols, platform services,
and other host programs; brokering part of that ecosystem would override host
behavior without creating a stronger OS trust boundary.

Host config may rewrite HTTPS to SSH or SSH to HTTPS. That changes only the host
route, never the package key. Authored canonical lineage stays the identity
input: known GitHub/GitLab adapters may normalize proven repository namespaces,
while generic Git lineage keeps transport, user, host, port, path case, and
suffix distinctions until an adapter proves equivalence. Effective routing never
merges distinct lineages.

This delegation covers only the transport and credential chain and never reopens
package-controlled execution. Closed protocols, noninteractive execution,
disabled redirects/hooks/replacements/filters/submodules, command construction,
output and lifetime limits, process-container cleanup, object-graph
verification, quarantine publication, and immutable snapshots all stay
compiler-owned. Uniform native limits may apply to the full child tree without
knowing descendant identities. Any control requiring an allowlist of host
transport/helper identities or writable state paths stays outside the universal
network path.

Repository initialization and inspection use the same execution boundary. Omega
imposes no executable or filesystem sandbox policy on the operator's Git;
operators wanting stronger isolation supply it via host, VM, container, or CI
policy, which Omega does not attest.

## Successful source custody

A successful Git resolution keeps only the facts downstream consumers actually
use: authored canonical lineage, requested revision, object format, commit and
root tree, materialized content identity, workspace-member projection, published
immutable snapshot identity, entry/byte/depth measurements, and the
compiler-owned limits applied to them.

Those facts describe the resolved source, and the lock records its immutable
pins and content identity. There is no canonical `GitSourceReceipt` over the
fetching process. Chosen executables, prepared commands, completion order,
platform-hardening dispositions, and operational telemetry neither mint source
custody nor alter source identity. Persisted bytes never mint a live resolver
result or skip source, object, snapshot, command-success, and concrete-bound
revalidation.

## Git acquisition

The resolver fetches into a fresh quarantine repository, verifies the commit and
tree against Git's content-addressed object graph, and materializes source with
checkout filters, hooks, submodules, and package execution disabled. Inspection
reconstructs modes, names, object IDs, and payloads from the selected tree.
Workspace selection reads only compiler-authorized declaration paths and
publishes only the verified selected member.

An unrelated `.gitmodules` blob or gitlink may stay inert in the authenticated
repository graph during named-member selection. Its mode, path, and object ID
still enter parent-tree authentication, and the resolver never opens or fetches
the gitlink commit. Whole-tree acquisition and selected member source reject
`.gitmodules` and gitlinks, and declaration selection never reads through a
gitlink. Independent repository members thus work without loading submodules or
inventing package edges; selected packages still declare their own dependencies.

“Verified” here means the materialized bytes and graph match the resolved Git
object identities. It neither authenticates a repository owner or publisher nor
adds endpoint claims beyond the host's ordinary Git/HTTPS/SSH policy.

The trusted parent independently revalidates command success, object identities,
materialized tree, cache custody, and source limits before publishing
`ResolvedGitSource`; helper output alone never issues a result.

Fetching from recorded commit/root-tree IDs keeps the authored request without
resolving its mutable selector, and offline mode runs no transport or discovery.
When exact fetching is allowed, only a clean exact full-ID absence response
permits fetching that commit; a failed command, malformed response, or custody
mismatch is not an absence signal. Present objects still require full
authentication. An absent recorded commit or root tree does not invalidate a
healthy offline cache, whereas descendant incompleteness or corruption fails
without automatic repair. These inert IDs are neither operation-local reuse pins
nor live source custody. Named-member acquisition uses the same recorded root
selection and authenticated declaration planner, then publishes only the chosen
member. The repository root-tree pin and materialized member-tree identity stay
separate and never substitute for each other.

A failed transport command is not cache corruption. After process cleanup, the
resolver restores its pre-fetch canonical Git config and keeps the entry only if
its repository custody still verifies; previously fetched exact objects remain
usable offline. A warm cache for an authored full commit ID is probed for that
exact object before deciding to fetch—cache presence alone never stands for a
successful fetch.

Missing `source.identity` marks an incomplete or invalidated entry. An
acquisition that permits fetching may discard that bounded cache child under its
entry lock and rebuild it through the verified acquisition path rather than
fabricating metadata over old objects. Offline and operation-local pin recovery
never rebuild. A recorded-pin rebuild fetches only the recorded commit, never
the authored selector. Corruption found during the current attempt still rejects
that attempt instead of turning into an absence signal or fallback fetch.

Pipeline consistency is compiler-owned even when hostile same-user isolation is
not. Resolution fixes one commit and tree, validates a private materialization,
and publishes an immutable snapshot. Later phases read that snapshot and its
content identity instead of rereading a mutable repository. Any detected drift
or mismatch between retained and consumed bytes rejects; the resolver never
mixes observations from different moments. Atomic publication and rechecks guard
correctness, reproducibility, and ordinary concurrent-edit races without
claiming to stop another process holding the invoking user's authority.

## Local sources

Local sources skip transport while keeping bounded, immutable custody. Ordinary
compilation captures the requested tree once into invocation-owned memory, and
declaration projection, import membership, and loading read that closed
inventory (including negative observations) instead of reopening the checkout.
Build derives canonical metadata from the same bytes, and its confined backing
may materialize privately for execution. Ordinary edits never publish a
persistent root snapshot.

Transaction candidates and retained foreign-package review still publish
read-only snapshots under resolver-owned storage and recheck live and published
trees before returning. Those persistence boundaries are separate from
invocation consumption, and neither claims protection against a same-user
process after resolution finishes.

Each regular-file copy checks its byte count and compares the open handle's
identity, length, permissions, and modification time before and after reading
(plus change time on Unix). The final name is checked without following links
through the open parent directory rather than an ambient path. Those host
observations detect drift without entering canonical source identity. At capture
close, the resolver rechecks selected files, directory identities, and included
names in every enumerated directory, including already-visited subtrees. Creating
or removing an excluded child may change its parent's metadata, which capture
tolerates. Drift checks assume quiescent selected inputs and cannot prove
whole-tree atomicity or catch edits that restore observed metadata. Later phases
read captured bytes so later host edits cannot mix a captured declaration with
different imported source. Persistent publication keeps its separate final
live-tree and snapshot checks.

Mutable local capture omits Git metadata, the root build-output directory, and
root `omega.lock` (including ASCII case variants) so project policy never hashes
itself through root source selection. Nested policy-named files stay source, and
links into excluded control state reject. Exact materialized/Git tree
verification keeps all files. Lock loading runs separately, so excluding the
file from source identity neither ignores accepted policy nor proves an audit.

Proposed local replacements use the same captured-tree materializer as ordinary
snapshots. They verify the expected old file digest, preserve unchanged entries
and executable bits, and enforce the proposed tree's byte limit before copying
the replacement. Final checks compare the snapshot against proposed content and
the live source against its pre-edit identity; the staged result records both
without claiming the proposed bytes are already live. Later source revalidation
catches intervening edits without claiming an atomic project-file transaction or
protection against the invoking user.

## Resource handling

The resolver enforces compiler-owned limits on source entries, source bytes,
depth, command count, captured output, and retained cache state. Commands have
deadlines and platform process-container cleanup. Native backends may also
enforce CPU, memory, file-size, descriptor, or process-count limits. These are
execution controls, not canonical evidence rows; universal networked resolution
claims neither aggregate transport-byte accounting nor direct endpoint
confinement.

These controls bound retained source and backend-enforced resources, but a
user-mode package manager cannot promise the host filesystem will never run out
of disk space. A quota-backed cache or stronger host sandbox may add that
guarantee without changing source identity. Disk-full, process-launch, network,
and credential failures remain ordinary resolution failures.

## Platform execution mechanisms

Platform mechanisms belong only where they directly enforce a concrete resource
or lifecycle property: Windows Job Objects for limits and kill-on-close
process-tree cleanup, and Unix resource limits for actual kernel bounds. They
publish no execution-trust or confinement guarantee.

Seatbelt/Landlock executable and filesystem policies, closed native-guarantee
matrices, and canonical platform-hardening observations are not part of the
universal resolver: they cannot stop hostile same-user replacement and may break
valid operator-selected Git setups. Stronger host isolation is an optional
deployment concern outside source admission. Likewise, the universal resolver
contains no forced CONNECT route, preselected transport/helper identity graph,
or endpoint/transfer receipt fields.

## Package and build separation

A dependency declaration chooses source location and revision; the host chooses
its secret store, key, agent, or credential broker. `build.omg` receives
compiler-owned build facets—never resolver environment, credentials, transport
handles, or an ambient filesystem. Package review inspects that exact resolved
source, and the install/update transaction records acceptance in the lock;
acquisition alone never accepts a package's capabilities or claims.
