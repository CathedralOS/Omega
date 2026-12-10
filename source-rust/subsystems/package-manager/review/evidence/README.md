# Package review evidence

`record` holds the package policy data stored in a lock. `encoding` projects
decisions, serializes canonical binary and text, and reads them back under the
caller's resource limits. Lock recovery, policy diffs, and acceptance checks use
these records directly. See the [schema](EVIDENCE_SCHEMA.md) and
[policy baseline](POLICY_BASELINE.md) for versions and coordinates.

`TerminalPermissionAcceptance::compare_policy` compares a proposed policy
against retained lock rows for the same package and target, checking the
version, coordinate, and meaning of every Terminal permission and component
assumption. The application must separately confirm that the proposal belongs to
its current checked product before running it; reading saved bytes grants no
execution permission.

## Issuing a fresh package review

The [package review contract](../../../../../wiki/spec/packages/review.md)
requires one complete review tied to the same source, Build, target, and
execution. The [candidate pass](../candidate/occurrences.rs) consumes the
in-memory project handoff from distinct issuers:

| Review fields | Required source |
| --- | --- |
| Source consumption commitment, consumed units, accepted semantic bindings | `CheckedSourceCustody` holds the frozen source trees and `PackageCompilationSubject`; source identity includes the selected source closure. |
| Build machine, evaluation usage, observed inputs and outputs, restricted requests | `select_build_machine` and `admit_build_machine` choose the Build; `PreparedBuildEvaluation` and the evaluated configuration own its completed run. Each request is a `build_consent::RestrictedBuildRequest` with bounds and grant root. |
| Build handoff | `PackageBuildHandoff` comes from package compilation; its package, target, source digest, and selection observations must match this occurrence. |
| Service and hosted-exit candidates | Each accepted semantic binding carries the supplier's declaration, compiled source, and checked service schema. Nominations stay independent of later consumer decisions. |
| Whole-package policy and its canonical byte count | Publication covers the full declared inventory, including unused public items. Native selection must match the same source and target for provider and permission rows. The encoder checks the completed baseline against the caller's budget. |

An explicit package review opens the Product from the Build that resolved that
occurrence, checks the full declaration inventory, and selects providers for the
target. The candidate pass joins the resulting policy to the source digest,
purpose, execution profile, and Build handoff before keeping it. Entryless
libraries follow the same flow. See
[Product policy projection](../../../compiler/build/planning/package_review/package_review.rs).

### Target-entry proposals

A nomination carries the supplier's checked declaration, role, and service
schema, which discovery passes to consumers via compilation inputs. Within one
invocation, the package manager reuses an earlier review if its inputs and
permissions still match ([review passes](../candidate/occurrences.rs)).

## Encoding

The [normalized policy baseline contract](POLICY_BASELINE.md) defines the
receipt-free components stored in locks; this crate owns their encoding without
adding an audit or certification step.

`encoding/` owns canonical framing and bounded recovery over stable records.
Capture and encoding trust the compilation they read; only recovering stored
bytes validates structure.

The external-supply component records a checked machine's external executable
supplies: full callable signature, requirement, binding, target, and producer
identity, omitting evaluator accounting and reconstruction receipts. Its
`OMEGA-EXTERNAL-SUPPLY-POLICY` encoding is version 10. Callable and external
rows preserve the authored target context across activation changes, with
family-member handles keeping it even when selection clears target markers.
Inactive private leaves remain disclosed with bindings normalized for their own
target without becoming selected providers, and pure-body tags without a catalog
entry stay inert data. The full baseline checks that callable and supply
contexts match and the normalized binding target is exact. Capture needs the
original checked signatures because the retired review format drops missing
results, nested progress routes, and conformance lifetime arguments.
`recover_canonical()` restores typed signatures, contracts, expressions, and
bindings without an old checkout or compiler run, rejecting unknown tags,
truncated or trailing fields, and noncanonical bytes. Retired tags (such as tag
0 string-backed import bootstrap in selected-provider and external-supply
bindings) fail by name and are never reused, preserving versions and bytes.
Callers can tighten byte, element, owned-storage, and depth limits. This
component is neither a lock record nor an acceptance decision.

The representation component records one package's complete representation
policy: opaque declarations, public producer conformances, every rederived
selection (including unused placement-only and checked-copy choices), and actual
calling demands. The selecting package owns its choices and demands even for
foreign opaques and carriers. The controlling build's empty lifetime list stays
distinct from a called requirement's list; names, spans, and compiler receipts
stay out of policy identity. `OMEGA-REPRESENTATION-POLICY` version 14 embeds
full calling and conformance meanings under one budget, checking ownership,
producer/selection links, and opaque-use coverage. It is inert policy, not
native evidence or an accepted lock.

The selected-provider component records the selected closure for one checked
root activation and target: typed schema and implementation links, authored
selections, and grants. Service signatures preserve structured types and static
contracts even without a calling plan; with a plan, schema application and
declaring requirement rejoin the full calling component. Service reach, direct
calls, progress subjects, and establishment routes keep exact declaration owners
apart from readable strings. Evaluated imports and syscalls keep producer and
binding meaning without receipts. Table bindings keep the data identity borrowed
by their leaf's first parameter, and installation rows keep both published
ceiling and checked implementation reach.

An operator or top-level requirement signature without static parameters is
borrowed from checked compilation. With static parameters, capture instantiates
through short borrowed reads of plan-layout rows, schemas, and the matched node,
rebuilding handle spans only where members change while keeping source links,
lifetime checks, and full signatures.

`OMEGA-SELECTED-PROVIDER-POLICY` version 24 stores grants inside their
normalized plan and links atomic family coordinates by canonical plan index.
Recovery checks family coverage and structural links under one shared budget.
Generic declaration families stay separate from D29 demands and implementation
evidence. This component is not an acceptance decision.

`project_checked_terminal_permission_policy` records supplied permissions
independently of selected providers or demand. Each permitted service keeps its
full method schema in declaration order (including unpermitted methods), root
static and lifetime parameter lists, structured signatures, and checked calling
context if present. Generic declarations stay symbolic rather than inventing a
closed provider or calling application, and an explicit empty class set differs
from absence. `OMEGA-TERMINAL-PERMISSION-POLICY` version 13 shares the service
codec and recovery budget with nested contracts and calling applications.
Accepted schema digests remain compiler-matching inputs rather than baseline
payload (UEFI's semantic schema still excludes its separate calling receipts).
Keeping checked calling context neither alters that key nor grants target-entry
ABI permissions, and no policy component replaces native containment or proves a
permission was accepted or used.

The callable component records boundary, public, selected-build, private
admission-claim, and private external-callable APIs for one checked root and
target. Private external leaves keep their own outer contracts and operational
promises even when unused; equal requirement and binding do not imply equal leaf
policy. `OMEGA-CALLABLE-POLICY` version 18 keeps full static and lifetime
signatures, ordered contracts, overload identities, and actual conformance
lifetime arguments alongside their equality partition. Published reach,
invocation, suspension, blocking, and termination promises stay separate from
checked summaries, with public suspension and blocking summaries using published
ceilings. Service-reach dependencies store concrete services and machine-binder
positions in the full static parameter list; structural binders cannot appear as
variables. Capture verifies checked dependencies against an independently
inferred request plan, and recovery rejects out-of-scope, structural, duplicate,
or unordered variables. Extracting a private helper or renaming a binder leaves
this unchanged, whereas adding a fixed service changes it even under an existing
bound. This covers open generic callables without replacing specialized
application evidence or proving Terminal Psi propagation. Crash guards (including
on nested static machines) keep typed expressions and foreign declaration
owners. Inferred body summaries supply conservative crash causes when their call
closure is complete, marking missing summaries explicitly rather than empty.
Guard refinements and private proof sites are omitted. Progress premises keep
entry-relative subjects and establishment requirements; mutation keeps the
checked entry write frame and completeness without private state coordinates.
Caller-local flows stay separate from the reachable-machine flow union, so
private helper names and unreachable helpers do not alter policy identity.
Recovery restores typed records under one budget, validates scopes and links,
and requires exact re-encoding without restoring proof tables, granting
permissions, or certifying assumptions.

`project_checked_package_policy` builds a `PackagePolicyBaseline` for one
checked root package and target. Its `OMEGA-PACKAGE-POLICY` version 33 envelope
combines all seven public declaration families, the components above, all
package-owned external supplies (including unused private leaves), dangerous
permissions and ceiling slack, semantic dependencies, and D29 application links.
Private semantic consumers group under their package while keeping dependency
kind, exposure, and attached cleanup declarations. D29 symbolic demands keep
producer callable coordinates and type-binder mappings; closed applications link
to canonical selected-plan indices and keep their authored implementation or
closed intrinsic without specialization state names or execution digests.

Public and nested signatures distinguish no result from an empty data result,
keep typed crash guards and full progress routes, and keep lexical static and
lifetime scopes. Signature-bearing components have individual versions in
`src/encoding/mod.rs` (callable policy is version 18 with authored target
context). Structural predicate paths store fixed indexes numerically, distinct
from fields and cases. Older versions require fresh comparison rather than a
guessed upgrade.

One budget governs bytes, elements, allocations, and depth across the whole
baseline with no nested envelopes or resets. Recovery checks package/target
agreement, scopes, ordering, cross-component links, and exact re-encoding
without an old checkout. This is not a lock or decision: the
[lock format](../../lockfile/README.md) joins it with source pins, the graph,
and past decisions. Source spans, proof evidence records, waiver/proof records, and
replay receipts are omitted.

`PackagePolicyBaseline::canonical_text()` writes the same traversal as named
fields, explicit options, ordered sequences, decimal scalars, quoted byte
strings, and named variants with wire tags (only digests use hex). The text
format is versioned separately from binary schemas. `recover_text_with_usage()`
rebuilds the bounded scalar stream inside an enclosing budget, runs typed
recovery, and verifies every byte by streaming the recovered value back through
the same traversal.

`PackagePolicyBaseline::canonical_rows_with_limits()` splits the baseline into
versioned comparison rows, each keeping its semantic coordinate (declaration
identity, not report position), canonical value, and readable text rather than a
digest alone. Selected provider plans, families, and closed D29 applications
share one association row because their plan indices only make sense together;
symbolic demands key separately by operator, producer callable, and type-binder
map.

Rows distinguish initial trust requirements from compatibility changes. Ordinary
public APIs and checked callables create no review gates; admission claims,
external supplies and their outer contracts, dangerous permissions, and explicit
permissions require review; claim-free representation policy and ceiling slack
recommend audit without blocking. These are inert findings, not decisions or
proof of review.

The manager's lock stores only those compact risk-bearing rows with full
readable meaning. Full compatibility rows stay fresh audit output, not saved API
or representation snapshots, and changes to them alone need no approval. Source
replacements and root-role changes are separate manager decisions. Recovering or
comparing compact acceptance never compiles old source.

Projection bounds the row table, key/binary/text buffers, traversal work, and
depth, measuring output before reserving memory so the manager can share one
budget across compared graphs (sizing and writing both consume the structural
budget). Any change to field names, variant labels, order, escaping, or framing
breaks a saved text record even with identical binary scalars.

Text caps at 32 MiB and binary at 4 MiB. Text recovery charges rebuilt binary
bytes, typed allocations, and binary-verification scratch against the 64 MiB
owned-storage cap, borrowing input text without allocating a second text buffer.
Markup depth has its own cap separate from semantic depth. Readable policy is
not a lock on its own.

`recover_text_with_usage()` returns owned-byte and element charges so an
enclosing document can deduct them before reading the next baseline without
resetting limits (covering binary reserve, typed allocations, and scratch, not
exact heap usage or acceptance). `canonical_text_with_element_count()` returns
the serializer's element count from one traversal so aggregate writers enforce
the same cap without re-walking baselines.

`validate_package_membership()` walks every typed package identity in the
baseline without allocating canonical output, including nested runtime types and
compiler-framed signature, lifetime-domain, callable, and binder identities
while ignoring literal text and authored paths. The source graph supplies the
membership test without needing direct edges, rebuilding foreign declarations,
or granting permissions. One budget covers lowerable nodes, depth, and unescape
scratch across both grammars and returns usage for enclosing locks. Failures
return `PackagePolicyMembershipFailure` with the error class and, for
`MalformedIdentity`, a bounded snippet of the innermost identity where parsing
stopped; limit exhaustion and unknown packages are never reported as malformed.

The runtime type grammar uses the closed tag list in
`language_semantics::type_identity::vocabulary`. The renderer writes only those
tags and the grammar reads or explicitly rejects each one, so mismatches fail to
compile or fail the `typed-trees` round-trip test rather than surfacing during
lock generation.

The crate root exports `project_checked_package_policy` and
`project_checked_terminal_permission_policy`. The manager owns comparison and
policy; this crate admits no packages or operations. Exact component tags and
revisions live in [`EVIDENCE_SCHEMA.md`](EVIDENCE_SCHEMA.md).
