# Normalized policy baseline

This page documents the full policy record the compiler builds for fresh checks
and audits. It is reference material, not a gate install or update must certify:
the project trusts whoever lands accepted policy, and these records neither
certify acceptance nor prove an audit happened.

The [evidence entrance](README.md) covers capture and encoding. The
[lock owner](../../lockfile/README.md) links sources to targets, wraps decision
history, and sets recovery limits. The
[lock specification](../../../../../wiki/spec/packages/locks.md) defines the
user-facing contract.

## Compiler projection and component recovery

Review emits bounded, inert (never executed) policy components separately from
its replay encoding.

A closed conformance component records the source-qualified declaration,
instantiated subject and trait, declaration-ordered type/const/machine
arguments, lifetime relationships, and which implementation satisfies each
requirement. It uses resolved arguments, including private named layout slots,
never diagnostic spellings. Lifetime indices reference the enclosing lifetime
list (telescope) so caller lifetime changes stay visible.

A physical calling component records evaluated placements, clobbers, entry
control, and machine-state promises. The full calling component adds the
boundary-trait application, declaring requirement application and lifetime
lists, semantic parameter and result types, and native parameter names and
origins in order. Inherited requirements keep their declaring trait separate
from the trait selecting their calling policy. Supplied type operands keep the
supplying conformance's regions ahead of the requirement's binders, and explicit
trait lifetime arguments share that numbering so two root arguments can name one
supplied region without merging a method binder. Open declarations have no
supplying lifetime list and keep authored crash limits separate from executable
applications. Nested static contracts preserve lexical lifetime scopes even when
an inner binder shadows an outer name, without rewriting checked proof or
expression handles. Callback rows record static binders, requirements,
destinations, layout-policy and schema applications, named inline fields, slot
applications, and target-closed geometry. Opaque uses record selected meanings,
shape paths, and placements; unused selections belong to representation policy.

Capture checks live compiler links and replays validation before dropping report
coordinates and digests; no evaluator machine name or native compact ID enters
the calling component. Recovery shares one byte, element, and allocation budget
across nested components and validates structure without reloading compiler or
native artifacts.

Representation policy keeps package-owned opaque declarations, public producer
conformances, every selected application (including unused placement-only
choices), and actual demands with their full calling applications separate.
Producer availability keeps its uninstantiated public lifetime list and invents
no selected application. Selection capture re-reads the controlling build even
when no selection survived; that build has no static or lifetime list, so
selected conformance lifetimes cannot bind to a called requirement's list.
Recovery checks selection ownership, producer links, and coverage of every
application's opaque demands.

Selected-provider policy rejoins selected plans to their checked typed schema
and implementation origin, re-reading the controlling build's selections and
grants before dropping receipt-based links. Every service keeps its structured
signature and contract-bearing static parameters even without a calling plan.
Inherited requirements keep their declaring owner and arguments separate from
the selecting schema. Service reach, direct calls, progress profiles, subject
projections, and establishment requirements keep exact source owners so equal
names in different packages never collide.

Version 71 adds each public domain's inherited requirements and each transparent
alias's expanded constituents. Each entry binds one declaration, its checked
carrier and index arguments, and its issuer routes. Every declaration in the set
must be satisfied; a route for one constituent grants no permission for another.
Versions 61 through 70 keep only recorded names and direct routes, leaving
inherited issuance unknown.

Version 74 adds evaluated `AccessPolicy` rules on each public domain and each
alias or inherited constituent: the policy implementation, whole-subject and
field reader/writer caller rules (with static application identity when
specialized), and per-field observation demands (`Inaccessible`, `Stable`,
`External`, or `Atomic` with `Exported`/`BindingPrivate` exposure). Versions 73
and earlier cannot store domain access plans.

Domain establishment routes distinguish checked and boundary requirements from
exact machines. Machine routes keep their package owner and normalized callable
identity. Public routes recover as inert policy; private issuer references use
the source-selection metadata exception without exposing ordinary call,
conformance, or private-type access. Private admission claims keep their own
policy requirements, and recovery never establishes result origin. Evaluated
bindings keep their producer and physical locator or syscall meaning without
evaluator accounting, keeping plain and evaluated syscalls distinct. Table
bindings keep the data declaration borrowed by their leaf's first parameter.
Grants and provider selections stay scoped to the activation target. Callable
and external-supply rows record via family-member handles whether code is
target-independent or an authored target member, even when selection clears a
machine's target marker. Inactive private external leaves stay disclosed with
bindings normalized for their authored profile rather than the activation's, and
supply and callable contexts must match. Unknown authored tags remain valid for
pure bodies, while physical external bindings require a catalogued profile. This
context is part of acceptance keys and readable meanings; older schemas require
fresh review. Grants live inside their full normalized plan, and atomic family
coordinates index the canonical plan rather than a report or receipt digest.
Generic family coverage claims no concrete application or standalone D29
implementation. Recovery checks all of this under the shared budget.

Terminal-permission policy records the exact service, full method schema,
generic declaration lifetime list, and each explicitly supplied requirement and
disposition. Unused permissions and unpermitted siblings stay visible, and an
explicit empty disposition differs from absence. Declaration parameters remain
symbolic until a checked application exists. Accepted-service schema checks run
first, including UEFI's separation of semantic permission identity from
target-owned calling permissions. Checked calling context is reviewable baseline
meaning, not a new permission key or a substitute for receiver-policy checks.

Callable policy keeps full static and lifetime signatures and exact overload
identities for public, boundary, selected-build, private admission-claim, and
private external-callable APIs. Unused external leaves keep their outer
contracts and operational promises separate from the requirement they implement;
an omitted suspension or blocking clause publishes the requirement's inherited
limit rather than an empty one. Actual conformance lifetime arguments stay
separate from their equality partition. Published reach, call, and operational
promises stay separate from checked summaries, with public suspension and
blocking summaries using published limits. Typed crash guards keep foreign
owners even in nested static signatures. Progress premises keep entry-relative
subjects, projections, and establishment requirements. Nominal membership keeps
a recursive subject and exact case classifier separate from construction and
equality; source-free recovery checks lexical scope and classifier identity
without rebuilding foreign data declarations or proving membership. Inferred
crash causes come from conservative body summaries, marking closures without a
summary as unknown rather than crash-free. The entry mutation frame records
completeness without private state coordinates. Caller-local flow facts stay
separate from the reachable-machine flow union, which keeps private helper
Uses/Stores, excludes unreachable helpers, and leaves caller-flow propagation
unchanged. Recovery preserves these meanings, not compiler proof or
crash-derivation tables.

Package policy combines these components with all seven public declaration
families, all package-owned external supplies, dangerous-permission and slack
rows, and source-semantic dependencies. Private implementation consumers are
grouped by package while keeping exact dependency identities, kinds, and
exposure. Public and nested static signatures keep "no result" distinct from a
declared data result, typed crash guards, and complete progress establishment
routes. D29 symbolic demands keep producer callable coordinates and direct
type-binder mappings. Closed applications keep their operator, application,
canonical selected-plan index, and authored implementation or closed intrinsic
meaning without specialization state or execution digests. Recovery joins a
named requirement to its operator coordinate by the declaring owner's namespace
(package digest or toolchain), never by an unqualified path. Closed
implementation rows cover only the selected activation; boundary calls in
inactive target-member bodies remain checked semantic input with full callable
and external-supply disclosure. Each use's machine origin sets this scope and
must match immutable source tracking; an unknown origin never justifies
omission.

Version 38 stores source positions of structural parameters for each public
trait requirement. For a signature with a scalar, a borrow, a scalar, and a
second borrow, the list is `[1, 3]`, so a returned borrow or domain
qualification with index 1 names the fourth source parameter. Recovery checks
that positions are ordered, valid, and cover every such index. Version 37 stays
readable and comparable when no borrow or qualification needs the list, and
other rows (including permissions and Build grants) keep their existing bytes.

One bounded envelope accounts for the baseline's resources and validates
package, target, and structural links without an old checkout. It excludes
source pins and decision history (owned by the lock), source-location sidecars,
and compiler waiver or proof evidence records. Fresh admission still runs the
compiler's proof checks, and recovering a component or baseline is never an
acceptance decision.

The compiler writes binary and named text forms from a single traversal. The
text spells out fields, variants, options, sequences, quoted values, and decimal
scalars instead of an opaque payload. Recovery checks typed meaning and requires
an exact text rerender, including field names and framing. The text format has
its own version and expansion cap, while binary reconstruction and typed
recovery share one storage budget. The manager composes source graph, pins, and
decision history.

The manager's lock stores one inert `PackagePolicyAcceptance` per source
package: exact canonical rows for admission-claim and external-implementation
callables, external supplies, dangerous capabilities, and terminal permissions.
Readable meanings survive, while full public APIs, ordinary callables, selected
providers, representation policy, source-semantic dependencies, and symbolic
demands stay fresh compiler and audit facts. Lock recovery never rebuilds this
model or compiles old source, and past acceptance never becomes fresh compiler
evidence. The lock owner defines framing, source joins, and accounting.

Decision history records the comparison identity, candidate source-subject link,
optional prior source link, and each choice on a row, root role, or source
replacement. Decisions on removed packages never index the candidate-only graph.
Version 2 stores decisions as bounded LF text with a fixed vocabulary, strictly
ordered subjects, and one accept or reject per subject. Capture checks the
finished resolution against the comparison and candidate source without rerunning
the compiler. Recovery trusts the project author and checks only structure,
limits, and candidate source links without old source or the old comparison;
rejections remain rejections. Version 1 indexed history remains readable as
written with no invented comparison. Neither format approves a changed candidate
or proves an audit happened.
