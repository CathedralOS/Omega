# Omega Package Manager

The [package manager](package_manager.rs) resolves sources, collects review
decisions, and writes accepted project files. The
[transaction](transaction/transaction.rs) holds the project lock while its
caller runs each Build and returns compiler findings (the application's Build
host still needs wiring to the relocated compiler).

[Source selection](../../../wiki/spec/packages/sources.md) defines the
requester-local graph and workspace-member rules; acquisition enforces the
[resolver security boundary](../../../wiki/spec/packages/resolver_security.md).

Omega follows a Cargo-style install/update model from repositories, adding
review of compiler-derived reachability, unsafe APIs, and assumptions. The lock
stores pins, the dependency graph, accepted policy, per-occurrence compilation
inputs, and decisions, trusting whoever lands it—no certified `PackageInstance`
or lock-acceptance proof evidence exists. Compiler proof/reach checks and native
artifact checks remain independent of installation.

```text
package-manager/
├── package_manager.rs            library entry and public package APIs
├── project/                      resolve dependencies and prepare Products for each target
├── dependencies/                 project preparation, declarations and source graphs
├── lockfile/                     recovery and journaled file publication
├── review/                       candidate evidence, comparisons and decisions
├── transaction/                  install, update, discard and resume
└── source-acquisition/  source acquisition
```

`PackageCommandTransaction` holds the project lock and review directory while
Build runs the requested targets, requiring every target to finish before
writing decisions or publishing files. Keeping the original proposal handle
borrowed ensures completion verifies the file admission actually read. The
manager discovers bindings, reuses matching reviews within one run, and compares
policies. The [project module](project/project.rs) resolves Build dependencies,
reusing each workspace member's first Build result, looking up providers by
Build aliases, and preparing dependencies for the host or deployment target.
Compilation calls `project::open_products` while review calls
`project::resolve_build_sources` over the same graph; Build runs declarations
and the compiler builds artifacts. Independent
[declaration](../compiler/build/inputs/declarations/README.md),
[output](../compiler/build/inputs/trees/README.md), and
[compilation-input](../compiler/build/inputs/README.md) crates sit below both
the compiler and this crate so the compiler never depends on install/update.
Acquisition tracks frozen source trees, the compiler records consumed units, and
review joins both to package policy.

[`PackageInspectionTransaction`](review/inspect_packages/README.md) implements
`omega packages audit`: it checks current source and pinned dependencies,
collects fresh findings, and compares them with accepted policy without writing
changes (`--details` prints full normalized policy).
`dependencies::stage_build_dependency_edit` applies an automatic declaration
edit to a proposed snapshot without touching live `build.omg`, checking the old
file's digest. The staged local resolver reads the proposed declaration while
keeping the original root path and context for identity and relative lookups.
The pin-aware resolver takes `GitDependencyPins` from the accepted graph and
selected package keys: unchanged Git requests keep their commit, tree, and
content (an empty update selection preserves all pins for install), selected Git
repos refresh together with reachable workspace members and relative Path edges,
unrelated repos stay pinned, and new or changed requests resolve normally. A
preserved pin with missing content fails offline or fetches its exact commit
without refreshing selectors.

`GitResolutionOptions::offline` blocks all fresh Git resolution and overrides
fetching of preserved pins. CLI `--offline` applies this to install/update and
reuses proposed pins on resume. Missing old source bytes limit code diffs only,
not policy comparison, and historical lookup respects offline mode.

`review::review_package_change_reusing` checks a resolved candidate for one
target (Psi checking rejects broken contracts) and compares its risk-bearing
rows against an optional lock baseline (no baseline means fresh review; old
source is unnecessary). `PackageChangeReview` provides findings and input for
the editable review file without reconstruction, native artifacts, or evidence
promotion.

Once resolved, `propose_lock_target` requires every choice to be accept,
rechecks source snapshots and selections, and builds an unwritten
`PackageLockTarget` from compact acceptance rows, decision history, semantic
bindings, and compiler input identity (captured before checking and rechecked
after). That identity combines the compiler's embedded build-input digest with
selected toolchain library content to catch stale inputs, not to vouch for a
run or audit. Rejected, foreign, or stale choices produce no proposal.
`publish_reviewed_package_change` matches the staged edit and target reviews to
live project bytes, writes commit intent, and publishes the pair under a project
mutex. After interruption, recovery finishes the write from recorded old/new
bytes unless unrelated edits occurred; ordinary preparation settles pending
writes before snapshotting. See [publication](lockfile/publication/README.md)
for file protocol details and [install and update](#install-and-update) for CLI
commands (`omega packages install`, `omega packages update`).

`begin_local_project_preparation` runs recovery and snapshot setup before source
resolution. Accepted discovery preserves pins and fetches only recorded commits.
Accepted compilation requires exact source identities for every occurrence
(including the local root), dependency projections, roles, and edges; any source
edit requires `omega packages update` before ordinary compilation. Local package
identity stays tied to its canonical path.

`BuildRequest` supports per-run `offline` mode: cached Git pins and unlocked
local graphs work, missing Git content fails without network access, and source,
compiler-identity, and lock formats stay unchanged.

Per the 2026-10-03 owner ruling, ordinary checks and native builds use accepted
compilation rather than candidate review. [Build](../compiler/build/README.md)
runs accepted compilation requests (including inspection and SDK callers).
`admit_project_compilation` returns ordered requests and a completion handle
holding staging, sponsors, and source trees; completion maps occurrence failures
to packages, checks compiler-library identity, and reports cleanup errors
without running the compiler. Every accepted occurrence's source and compiler
identities must match its lock record before Build runs: matches supply stored
semantic bindings; mismatches fail with the package name and
`omega packages update`, never running inline audits or rewriting locks.
Dependency checking follows the consumer's `use` items and transitive module
closure rather than compiling every dependency's package root, keeping root
entry, scoped Build execution, generated-source tracking, trust checks, and
observations intact without re-running Build for reporting.

Checking and native compilation without a lock (including `omega run`) work,
creating no accepted state and passing no accepted bindings, restricted-build
grants, or root terminal permissions (`admit_accepted_contexts` passes none).
Malformed or obsolete locks fail rather than acting as missing. Full discovery
and review happen only in explicit review, acceptance, or update commands.

Candidate checking runs the scoped build evaluator and may read inputs, write
disposable outputs, and log even when checking later fails. Runtime boundary
services fail before authored builds run, package runtime decisions grant no
build/resolver permissions, and accepted files stay untouched.

Compilation checks opaque visibility, conformance validity, and by-value
representation demands directly without reading review projections. The
consumer's Build chooses representations for combined source compilation; a
dependency's historical root-build choice does not compete. Separate artifact
composition still requires representation agreement.

Package-aware native builds take a `PreparedLocalProject` with the source
closure and accepted `omega.lock` target section, failing before Build if
unaccepted. Matching source and compiler identities reuse stored bindings with
no fresh review or second approval file; mismatches prompt for
`omega packages update`. Native builds never modify acceptance, keep source-only
edits visible in audit/review, and constrain production by retained permissions
while leaving receiver policy separate.

The CLI update/resume regression test reaches the independent native publication
gate, though executable publication remains blocked until function-validation
evidence lands under
[`TARGET-MATRICES`](../../../TASKS_OPTIMIZER.md#verification-and-rollout).
Native artifact validation does not imply publication succeeded.

`declarations` reads statically checked package declarations from `build.omg`
(Omega has no second manifest); `resolution` binds immutable sources into one
closure; `review` derives compiler facts and root-owned decisions without a
second approval pass. Psi's call and normal-exit checks (including tail calls)
judge source contracts and feed review policy.

Ordinary accepted compilation reads lock Terminal permission rows directly
without repeating review. Build-host permissions never leak into product native
permissions even on the same target; changed requirements need ordinary review.

Only explicit artifact admission renders a receiver-policy verdict; ordinary
builds make no receiver claim, neither blocking production nor inventing grants.
Install/update surfaces restricted build requests before execution, stores
decisions in the lock, and requires live host grants under
[restricted-build acceptance](../../../wiki/spec/packages/acceptance.md#restricted-build-acceptance).
Reading captured source/named inputs with bounded private staging needs no
restricted decision (owned and cleaned up by the filesystem sponsor; generic
directory sponsors get no exemption), while broader host scopes raise restricted
requests whose lock records stay distinct from live invocation grants.

The manager reads the root Product's terminal permissions after verifying
target, compiler, source closure, and bindings. Saved Psi hosts can open a
pinned application lock and recover reviewed providers via
[`ReviewedHostPackages`](dependencies/reviewed_host_packages.rs).

Candidate review visits Product and Build occurrences in dependency order,
opening each Product from the Build that resolved its sources, checking all
published declarations (including unused exports), and selecting target
providers. Consumers whose bindings change during discovery are rechecked with
settled bindings ([review passes](review/candidate/candidate.rs)). On a second
pass within the same review, a package reuses its first result if entry, inputs,
Build observations, permissions, and target handoff still match; later
invocations start fresh for local, Git, workspace, root, and grant-bearing
packages, while immutable bundled toolchain dependencies may restore
custody-verified compiler review records from `bundled-review-store/v1` keyed
by exact compiler/library identity, target, and canonical Build/compilation
inputs ([bundled review store](review/candidate/bundled_review_store.rs)). The
closure caps canonical policy data at 64 MiB
([occurrence review](review/candidate/occurrences.rs)).

Acquisition ties each declaration and dependency ledger to the immutable capture
that ran its Build so a staged Build can reference the captured package; later
stages keep that selection only after source assembly rejoins typed sources, and
workspace membership requires that Build to finish.

Install and update live in `package_manager.rs`, recording baselines and
decisions directly without certifying anything.

`lock/decisions` records choices against the full canonical source subject.
`HistoricalPackagePolicyDecisions::capture_policy` takes the policy comparison
and resolved choices; version 2 keeps the comparison digest, optional prior
source link, and typed row, root-role, and source-replacement subjects without
indexing removed packages into the candidate graph. Recovery checks the record
against its source subject and comparison digest; decisions stay trusted project
records, not fresh authorization or audit proof.

`lock::PackageLock` combines that history with the immutable source graph and
one `PackagePolicyOccurrence` per source-package/purpose pair, each holding
compact `PackagePolicyAcceptance` and required `AcceptedPackageCompilation`
(compiler identity and semantic bindings). Target sections sort by canonical
target identity, share one target-independent source graph, and match baselines
and decisions to their source subjects; using them checks current source and
compiler identities rather than repeating review. Acceptance keeps full readable
canonical rows for admission-claim and external-implementation callables,
external supplies, dangerous capabilities, and terminal permissions—not a
recovered `PackagePolicyBaseline` or fresh evidence. Full APIs, ordinary
callables, provider tables, representations, semantic dependencies, and symbolic
demands stay in explicit review/audit; binding inputs store only role/owner/declaration,
schema and plan digests, and terminal permissions.

Version 4 `omega.lock` text frames source, compact acceptance, accepted
compilation, and decision sections by explicit byte length; older versions
(including version 3) fail rather than guessing inputs. Loading needs no
checkout, acquisition, compiler run, proof evidence, or native replay,
validating framing, canonical meaning, and links under
`PackageLockRecoveryLimits` (bounding input, owned storage including scratch,
targets, package rows, dependency requests, policy/binding/permission/class
items, semantic identity nodes, and decisions—shared across targets, excluding
allocator overhead and borrowed input). Serialization enforces the same
per-section limits, freeing scratch between sections. Install/update preserves
all accepted targets when publishing.

Source diffs read old bytes from the recorded Git commit, verified cached local
snapshots, matching current trees, or an unchanged live root—looking up local
history by resolver-known origin and content pin rather than a path from the
lock. Missing or corrupt old bytes fall back to standalone candidate output
without relaxing live-source checks for compilation.

`review::compare_package_policy_changes` compares an optional accepted target
against a freshly checked candidate (absent baseline = initial review), joining
the union of exact package keys and risk-bearing rows including removed packages
without inventing candidate paths or merging same-named packages across
lineages. Capability comparison builds one borrowed predecessor tree for
shortest explanation paths (ties broken by edge order, purpose, and ordinal),
stopping early on one-off queries.

Root-role changes record directional compatibility findings (package to
application breaks dependency compatibility; application to package breaks
activation) requiring a decision on the same root; changing root identity needs
a source-replacement decision. Dependency replacements pair requester key and
local alias and flag differing selected keys across all occurrences (including
transitive/diamond uses) alongside row changes. `source_replacements()` orders
the root first, then requester/alias bindings canonically. Revision updates
keeping the key, declaration reorders, and alias renames keeping the package are
not replacements; separate aliases stay separate adds/removes, and unrelated
packages are never paired by name or position. Replacements share the
changed-row count and context-byte caps.

Reports list added, removed, and changed rows with full old/new meanings,
required decisions, and audit recommendations, keeping unchanged dangerous
permissions, external supplies, slack, and source edits visible. Source
subjects, policies, and fresh compiler/source/build digests feed versioned
comparison fingerprints; old policy never becomes a compiler review, and both
graphs share one resource budget. Pure API/representation rebuilds need no
approval; risk rows, source replacements, and root-role changes each need a
decision; source edits recommend audit without compiling old source.

`review::resolve_package_policy_decisions` checks that every required row,
root-role change, and source replacement has one accept or reject choice (empty
set allowed when none required), rejecting missing, duplicate, unknown,
advisory-only, or wrong-comparison choices without needing old checkouts or
candidate indices for removed packages. Choices sort canonically and keep
rejections without certifying an audit.

`review::render_package_policy_review` writes editable `pending` decisions beside
before/after rows, source replacements, root-role changes, pins, dependency
paths, and audit recommendations. Package prose is excluded, source IDs are
quoted, and policy strings use codec escaping.
`review::recover_package_policy_review` accepts only `accept`/`reject` edits,
regenerating findings to confirm unchanged framing and meaning under LF text and
caller byte limits—checking resume consistency, not certifying review or author
identity. `all_required_changes_accepted` checks choices only; publication still
runs candidate and project-file checks.

Related contracts and usage:

- [Package workflow](../../../wiki/language_guide/packages.md)
- [Build declarations and identity](../../../wiki/spec/build/declarations.md)
- [Package acceptance](../../../wiki/spec/packages/acceptance.md)
- [Ordinary libraries and semantic bindings](../../../wiki/spec/packages/toolchain.md)
- [`TASKS.md`](../../../TASKS.md)

## Install and update

Enter through [package transaction](transaction/transaction.rs). CLI parsing
lives in `../../application/src/arguments/packages.rs`; this crate owns
resolution, checking, review, and publication.

```text
transaction/transaction.rs            command admission, decision join and publication
transaction/planning.rs      dependency edits and exact update selections
transaction/change_decisions.rs    review findings and project decisions
transaction/source_review/source_review.rs       bounded source diagnostics
transaction/state.rs       retained proposal and review files
transaction/proposal.rs    restart record and bounded framing
```

```text
omega packages install <source> [--rev <revision>] [--package <declared-name>] [--as <alias>]
omega packages update [package-or-alias...] [--to <revision>]
omega packages install --resume
omega packages update --resume
omega <install|update> --discard-review
```

Both commands accept `--project <dir>` (default `.`) and repeated
`--target <name>`, retaining existing lock targets and adding new ones (first
acceptance defaults to host). The project needs a valid `build.omg`.

New commands also take repeated `--build-input <path>` and
`--optional-build-input <path>` matching compilation and audit: list all root
source files including `build.omg` (directories include subtrees); dependencies
keep their own inventories. Missing required inputs fail before Build runs, and
neither flag grants host access or accepts policy. Pending reviews preserve this
selection across targets and passes; `--resume` reuses it, rechecks frozen
source, and recompiles fresh without widening the view. Resume and discard
reject input flags—discard and restart to change inputs. Proposal format 2
stores this intent; discard older proposals (existing locks are unaffected).

`--offline` blocks network acquisition: local work and cached accepted/proposed
Git pins keep working, missing recorded content fails without modifying accepted
files, and new or explicitly refreshed Git requests fail even if a moving ref
was cached. `omega packages update --offline` will not silently keep repos it
was asked to update; resolve online first, then finish with
`omega packages update --resume --offline` (likewise for install/resume and
workspace packages). `--offline` also stops old-source diff fetching (falling
back to standalone candidate diffs while lock policy supplies capability
comparison) without disabling checking, scoped build outputs, review decisions,
or publication recovery. It is not a runtime sandbox.

Install accepts Git HTTPS/SSH and local paths. Fetched `build.omg` sets the
package name and default alias; `--as` overrides the local alias, and Git
defaults to `HEAD` without `--rev`. `--package <declared-name>` selects a Git
workspace member by its declared name inside the verified workspace (no member
paths; omitted = root; local sources use their directory directly). Unknown or
duplicate names fail before publication:

```text
omega packages install https://example.org/team/libraries.git --package exact-math
omega packages install https://example.org/team/libraries.git --package exact-math --as math
```

Selection persists through review so resume needs no `--package`. Automatic
edits stay in the direct build entry before transfers or nested states; complex
layouts emit a manual-patch diagnostic instead of risking a bad rewrite.

Unselected update refreshes the graph. Selections match a root alias first, else
a unique package name; selected Git repos update together while unrelated repos
keep exact pins. `--to` requires one root-authored Git selection. A missing lock
needs an unselected update and fresh review; unsupported lock formats fail
before acquisition. Old review files never substitute for a lock baseline or
auto-approve dangerous dependencies.

Blocking findings exit 3 without changing accepted files. Edit each `pending` to
`accept` or `reject` (nothing else) in the reported review files, then rerun
with `--resume`; any rejection stops publication. Findings hold complete
compiler policy changes and audit recommendations, not package prose or audit
proof. Nonblocking updates publish immediately, while retained dangerous
permissions still recommend audit on upgrades.

Compiler failures exit 1 with package, phase, and escaped stderr diagnostics
(capped at 16 diagnostics, 4 KiB per message, 256-byte package names, with
explicit omission markers, keeping available byte spans and filenames without a
source map to invent missing paths/lines) and publish nothing.

Ignored `build/package-manager/` holds:

- `proposal`: candidate pins, proposed build bytes, targets, root inputs, and
  original file/source identities for resume.
- `review-<target>.txt`: compiler findings and editable decisions.
- `source-diff.txt`: separate escaped source patches regenerated on resume
  (untrusted source data, never decision input).
- `check-<target>/`: disposable compiler/build outputs.
- `transaction.lock` and `pending`: publication mutex and commit journal owned
  by [publication](lockfile/publication/README.md).

Resume fetches only proposed exact pins (when needed and online), recompiles,
and rejects any change in source, graph, accepted files, or findings. Source
diffs recover recorded Git commits/members without refreshing selectors and read
changed local sources from verified cache snapshots (matching local origin and
content pin), unchanged candidate trees, or an exact live root. Missing/corrupt
old snapshots produce standalone output while policy comparison continues,
explicitly noting unavailable old source, binary files, and rendering caps
(8 MiB shared patch cap plus per-package caps; never enters capability review or
decisions).

`--discard-review` deletes the proposal while leaving review files as
diagnostics and leaving accepted files and publication recovery intact. Every
operation recovers pending commit intent before reading accepted files.

The application coordinator submits dependency requests as Build emits them;
package management never scans Build source to discover a graph. Each immutable
request resolves and passes review before installing as a typed Build binding,
completing the graph only after every Build returns and all requests join (so a
missing transitive package can fail after earlier benign observations or staging
writes, without publishing). Builds never receive runtime boundary services or
resolver credentials, and paths stay relative to compiler-supplied roots (no
absolute paths or `..`). Publication verifies build-input bytes even when edits
leave generated source and policy unchanged. Generated machines can combine
service identities into new reach rows while keeping existing row IDs and
meanings under normal effect and capability review, subject to compiler support;
accepting a review cannot enable unsupported compiler cases, and separate
native/compiler acceptance policy remains outside this transaction.
