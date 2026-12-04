# Package acceptance

Under [staged package inputs](staged_inputs.md), install and update edit source
and the compiler checks each consumer's reach ceiling, with optional review for
candidate findings. The lock comparisons and declaration/lock transaction below
specify the version 4 path during migration. Restricted-execution approvals stay
caller-owned. The staged design retires assumed provider bindings and enforces
[Unsafe admission](../resources/native_borrows.md#build-admission-and-diagnostics)
on each dependency edge.

The package service resolves and installs source dependencies, checks their
supported graph, and compares compiler-derived authority and assumptions against
project acceptance. A fresh audit also reports the complete public API and
representation findings. Native emission is separate.
[Build declarations](../build/declarations.md) owns graph and package identity;
[compiler-derived review](review.md) owns report completeness and identity.

## Requests and project decisions

`build.omg` declares requested sources, purpose-scoped aliases, and build
selections. `omega.lock` records exact resolutions, build/product edges,
accepted normalized policy for reviewed purposes, execution profiles and product
targets, accepted semantic bindings, compiler input identity, and explicit
project decisions. Dependency rows carry no package-asserted trusted capability
manifests.

Decision `staged-build-capability-attenuation` (2026-10-28): keep three roles
distinct:

- Build code requests dependencies and providers and may add restrictions.
- The lock records reviewed decisions and accepted meaning.
- The invocation supplies actual capabilities and backing.

A source restriction never grants an operation, and acceptance is neither a
capability nor a policy program. Large authored policies may live in ordinary
selected or imported modules, but a package cannot approve its own request.
Check each reached stage before its restricted effects, preserving its exact
dependency and delegated-context identity. Different filesystem views cannot
reuse an execution just because the package or requested reach matches.
Receiver and deployment policy stay a separate admission boundary.

A project trusts whoever edits and lands its lock. Parsing, content checks,
graph validation, and transaction consistency catch malformed state, wrong
inputs, and races; they do not authenticate review against that person. A lock
is neither a safety certificate nor proof that anyone audited the code. Project
review and branch or build-machine policy remain the project's responsibility.

Retained acceptance cannot validate a false proof or hide reachable authority.
Source checking derives proofs and reachable authority from the selected code; a
cached analysis is not an admission certificate, and the compiler keeps no
implicit disk-backed dependency checking cache or pre-checked bundled-package
privilege ([compiler storage](../build/compiler_storage.md#the-rule)). Keep
enough normalized policy to explain changes without the old checkout, not only
opaque hashes. The lock uses versioned, deterministic LF text owned by
[its codec](../../../source-rust/subsystems/package-manager/lockfile/README.md).

## Ordinary compilation

The owner ruling of 2026-10-03 separates compilation from accepting new package
code. Ordinary compilation compares every accepted occurrence's source identity
and compiler input identity against the lock—including the local root and each
dependency in its exact Product or Build context. On a match, it uses the
retained occurrence-scoped semantic bindings and skips package review. On a
mismatch, it rejects, names the package and `omega packages update`, and runs no
inline audit or acceptance rewrite.

Full-package review and its discovery and bound passes belong only to explicit
review, acceptance, and update workflows. Admitting, updating, or auditing a
revision validates its entire declared inventory as a
[validation subject](../build/validation_subjects.md), unused declarations
included; an invalid declaration is a validation failure, not an optional
acceptance choice. Ordinary dependency product checking instead loads only the
modules selected by the consumer's `use` items and their transitive imports, not
the dependency's package root. This changes review orchestration, not language
validity: normal source, proof, representation, provider, and native artifact
checks still run on the compiled program.

Before native emission, the checked root's supplied terminal permissions must
match its retained Product acceptance rows in exact coordinate and canonical
meaning. This narrow join checks the current program without running a full
package review. Dependency and Build occurrences never grant root terminal
authority, and receiver policy stays separate.

Compiler input identity combines the build-produced compiler digest with the
selected toolchain library content. It flags stale accepted inputs—not a
malicious compiler or host—and does not prove a person audited the code. A
changed compiler identity requires explicit review before reusing accepted
inputs. The project still trusts whoever lands the lock.

An absent lock allows development checking and native compilation through the
same package route, supplying no accepted semantic bindings, restricted-build
grants, or receiver permissions and creating no acceptance state. Dependencies
requiring those inputs still need explicit review. When a lock exists, its exact
target and occurrence inputs must match before Build execution; malformed,
obsolete, or stale locks never fall back to unlocked requests. Format version 4
requires accepted compilation inputs on every route, including review and
update. Archive an obsolete lock before starting a fresh review; the new lock
records decisions made against the current candidate.

## Review and publication

1. Resolve the complete candidate and exact sources.
2. Check the build closure and review restricted build requests before running them; after authorized build work, check generated source and transitive product authority.
3. Compare the risk-bearing projection against compact lock acceptance.
4. Resolve required decisions for that exact comparison.
5. Publish the declaration/lock pair with interruption recovery.

New dangerous authority, critical service reach under the
[core-plus-root audit policy](review.md#critical-service-audit-policy), or
explicit trust-bearing assumptions require acceptance. Fully checked candidates
without blocking findings need no approval ceremony. This includes canonical
assumptions attached to independently verified components under
[consumer acceptance and Build attenuation](../build/component_publication.md#consumer-acceptance-and-build-attenuation):
review their readable meaning and exact component/subject, profile, occurrence,
and target scope, store the accepted rows in the consumer's lock, and pass them
to verification. A dependency's Build declaration, copied digest, or own lock
cannot approve its assumptions for the consumer. Root grants still accept the
root's own claims.

Optional Build attenuation narrows the accepted ceiling for a selected product
rather than acting as another approval channel: omission keeps the ceiling,
explicit empty allows none in that category, and widening rejects. Selected
demands must fit the effective ceiling. Ordinary noncritical reach and fully
checked APIs need no approval ceremony, and source effect contracts and
enforceable authority still apply independently. Accepting an assumption proves
no environmental premise and grants no host or installation authority. The
retired `Build::accept_component_assumption` call does not replace this
workflow.

Capability and assumption changes (including removals) follow the comparison
policy; source replacements and root-role changes also require decisions.
Rebuildable public API, ordinary checked-callable, provider-selection,
representation, and semantic-dependency changes alone need no approval, though
fresh checks and audit still report them and source changes stay visible.
Unchanged dangerous authority recommends code audit rather than recurring
approval because identical permissions do not imply identical behavior. A source
diff aids audit; it is not a security control.

Missing old source limits code review, not comparison against normalized
accepted policy; comparison needs no old-source compiler analysis and recommends
a standalone candidate audit. In an explicit acceptance workflow, a missing lock
starts a fresh complete review, whereas a malformed or unsupported lock rejects
with recovery guidance instead of silently becoming empty acceptance. Locked
compilation never refreshes tags or branches. Source-plus-alias changes may be
treated as removal and addition without guessing replacement pairings.

Editable decisions bind exact compiler findings, not package prose or model
advice. Stale candidates or decisions reject and leave accepted files untouched.
Compiler-rendered triage uses bounded escaped identifiers, and source diffs stay
untrusted even when structurally escaped. The package workflow requires no model
service or audit attestation.

Review input joins resolver custody and compiler rows one-to-one by package key,
immutable resolution, dependency purpose, and execution-profile/product-target
occurrence. Duplicate rows, package/projection mismatches, and mixed occurrence
contexts reject before policy comparison or source rendering. Recovered
old-source custody must match its baseline row; unavailable source is recorded
as absent, never guessed.

Keep compiler findings and hostile source in separate bounded frames. Source
packets preserve deterministic raw-tree changes—modes, directories, symlinks,
entry kinds, and line endings—under independent capture, metadata, line,
algorithm-work, trace-memory, and output limits. Binary or non-UTF-8 changes
stay commitment-visible but incomplete for model review, recommending standalone
audit. Exceeding any packet limit rejects instead of silently truncating
evidence.

## Assumed binding contract acceptance

Historical version 4 approvals could assert a relationship between different
contracts. The current lock reader rejects those rows. Remove the registration,
migrate the provider or its adapter to the caller's checked contract, and review
the new implementation and its actual authority under current package rules.
[Provider contract migration](../build/assumed_binding_contracts.md) ·
[Lock migration](locks.md)

## Restricted-build acceptance

`omega packages install`, `omega packages update`, and package audit report
restricted build-time requests separately from product/runtime authority. They
show direct and transitive requests, originating package and dependency path,
build purpose, operation, logical resource scope, bounds, and execution profile
and target. The audit shows what may run during compilation, not just what the
resulting binary may do. Broad risk labels or a package's own assurances never
replace these checked requests.

Enabled [test groups](../build/testing.md), their fixture setup, and their
selected providers belong in this build-time review, retaining their test/group
origin rather than merging into runtime acceptance. Unaccepted restricted test
execution stops before the action even if the build entry itself is benign. Test
registration, dependency locks, and provider requests cannot widen the root's
delegated capabilities or replace its virtual filesystem with a real one.
Changed enablement or provider selections require fresh review; a previously
disabled group is not an execution grant.

In a source-based staged Build, the invocation supplies the root's grants, and
each parent's explicit delegation at registration approves the named child to
act within those bounds. Omission grants nothing. This applies at every
dependency hop and in unattended builds. Staged admission needs no extra
approval record and never discovers a neighboring `omega.lock`. The compiler
checks service reach before entry and enforces each operation against the
activation's grants at use.
[Program launch](../build/program_launch.md#grant-and-delegation) illustrates
the rule for computed paths.

In the version 4 lock workflow, before running a restricted build action, the
manager compares its normalized request against the consuming project's lock
policy. New or widened requests require explicit acceptance through the ordinary
install/update review and resume flow; removals and other changes stay visible
under comparison rules. Unchanged accepted requests need no recurring approval,
changed source stays audit-visible even with unchanged authority, and benign
snapshot/staging work needs no restricted-action decision.

When checking needs an unaccepted action, the manager stops before executing it
and displays the pending build requests with the audit marked incomplete. On
resume, it rechecks the exact candidate, decision scope, and executor grants
before running the action, then finishes generated-source and product review.
Approving that build phase does not approve unchecked generated code. Store
explicit decisions in the recoverable review transaction and publish them into
`omega.lock` only through the checked declaration/lock flow; rejection leaves
the prior lock unchanged. Host effects already executed have no implicit
rollback.

Ordinary compilation consumes those decisions without inventing or widening
them. Invocation grants must still supply the accepted scoped resources; a
missing grant rejects before use. Dependency locks, runtime permissions, and
resolver credentials never authorize a dependency's build-host access. The lock
stores decisions—not credentials, machine-specific absolute paths, ephemeral
capabilities, or a second ecosystem admission policy.

## Authority boundaries

Build execution may perform admitted scoped effects even if later checking
fails, though [staged output rules](../build/scoped_execution.md#staged-products-and-failure)
forbid publishing a successful result set after failure. Admitted live-host
effects have no implicit rollback. Runtime acceptance grants neither build-host
nor resolver authority. Dependencies cannot override the consuming root's
provider authority. The compiler rejects false reach ceilings, invalid proofs,
spoofed nominal owners, and missing analysis; unsupported information never
becomes an empty permission set.

An unbound static machine parameter contributes contractual reach rather than an
inferred implementation, and unresolved installation-bound public reach rejects
explicitly. Claim-free opaque boundary data recommends representation and code
audit without inventing a proof claim. Derive each finding from the earliest
checked representation that establishes it; unsupported native guarantees block
only candidates needing them, not all package installation.

Git and SSH rely on operator tooling and host policy. Omega owns safe command
construction, fetched-source validation, bounds, and separation from downloaded
code—not host attestation or desktop isolation. Extra compiler and native
receipts belong to their artifacts or caches, not lock acceptance.

Locked native preparation uses the same identity-matched accepted occurrence
inputs instead of reconstructing a fresh package review. Stale or missing
acceptance directs the user to `omega packages update`; no second native
approval file exists. This waives none of compiler proof checks, enforceable
terminal permissions, or build-execution grants. Receiver policy applies
separately at explicit admission or installation, not during ordinary
compilation; no receiver policy means no receiver-admission claim rather than a
deny-all production gate or inferred execution permission.

Acceptance binds permission and assumption meaning, not diagnostic wording or
presentation. Unknown semantic-schema compatibility requires full reconstruction
and fresh admission, never guessed equivalence. Resolution-only updates preserve
accepted permissions and assumptions without adding grants; this is semantic
preservation rather than byte-identical serialization, because source and
comparison commitments may change. An absent baseline stays absent until
explicit acceptance.

## Review transaction

Compare both complete source graphs and targets, including removed packages,
directional root-role changes, and replacements at exact requester/purpose/alias
edges. For each package compare complete canonical acceptance rows (including
removals) rather than substituting digest equality or a partial summary. Each
required change needs one decision; advisory-only rows need none. Preserve
displayed old/new policy, resolutions, dependency paths, and the full comparison
identity; a decision for one comparison never authorizes another.

The editable document allows only `pending` to `accept`/`reject` edits. On
resume, the manager regenerates findings and checks exact display, framing, and
complete decision coverage, with no audit receipt or package-prose channel. The
sole blanket approval is the explicit `--dangerously-accept-all` flag: it makes
the exact reviewer edit (`pending` to `accept`) on every decision in the
generated document and resumes through the same regeneration and checks, so
`omega.lock` records the same acceptance as a hand edit. It never activates by
default, from configuration, or from package content. Rejection blocks accepting
that candidate, and complete accepting choices still need fresh source and
project checks before publication.

Stage proposed build bytes in an immutable candidate while keeping the live
root, lineage, relative-dependency base, and source/file identities. Check all
selected targets and publish only the reviewed declaration/lock pair. The
transaction is recoverable rather than two simultaneously visible renames:
recover pending intent before reading accepted state, stop on unrelated edits,
and never delete pending publication state as disposable cache. Command and
interruption behavior live with the
[command](../../../source-rust/subsystems/package-manager/README.md#install-and-update)
and [publication](../../../source-rust/subsystems/package-manager/lockfile/publication/README.md)
owners.
