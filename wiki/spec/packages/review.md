# Compiler-derived package review

The [source-based update workflow](staged_inputs.md#installing-and-updating)
can report current reach without a stored baseline; comparisons against
accepted lock rows below apply to lock-based acceptance. A missing prior result
leaves the change unknown; candidate admission still checks the actual
constraints.

[Acceptance](acceptance.md) owns project decisions and the publication
transaction. This contract defines the facts shown for that decision, not a
second acceptance authority or an executable package format.

## When review runs

Full-package review and its discovery and bound passes run only in explicit
review, acceptance, and update workflows.
Ordinary compilation never re-reviews an accepted package: it checks every
occurrence's source identity and compiler input identity against the lock
(including root and dependency Product/Build occurrences) and consumes the
accepted bindings on a match. On a mismatch, it rejects with the package name
and `omega packages update` instead of auditing inline.

Ordinary dependency product checking walks only the consumer's imported modules
and their transitive imports, not each dependency's package root, while still
running full language, proof, representation, and native checks on the compiled
program. Without a lock, development checking, native builds, and `omega run`
still use the same package route, but create no acceptance and supply no
accepted bindings, restricted-build grants, or receiver permissions; see
[locks](locks.md). A malformed, obsolete, or stale lock rejects rather than
falling back to unlocked mode. See
[ordinary compilation](acceptance.md#ordinary-compilation).

<a id="package-review-empty-policy-sections"></a>

## Complete checked findings

In an explicit review workflow, successful checking produces a complete report
for the exact source graph and target: public API contracts, declared and
inferred reach, reachable implementation authority, selected providers, opaque
executable supplies, accepted assumptions, and relevant build or
generated-source facts. Unused dangerous public APIs stay reviewable even when
not reached by the selected program.

By default, `omega packages audit` shows the boundary trait declaring an API's
promise, the promise itself, and the selected provider or external
implementation the consumer relies on. It reports external supplies and which
opaque representations are available, selected, and required from checked
findings.

The report lists each reviewed domain's effective issuance (with aliases and
inherited restrictions expanded) and where the domain appears: parameter types,
results, fields, and predicates. It flags unrestricted issuance on any domain
used at a boundary or service interface, plus any change from restricted to
unrestricted. Unrestricted issuance is a finding to read, not an error: a
classification such as a unit or proved range is intentionally open, and the
report cannot distinguish that from a credential missing its restriction.

Report `Unsafe` and the originating operation transitively, including the
dependency path and direct or per-edge admission. Treat any use of `Unsafe` in
a library as malicious.
[Required diagnostic](../resources/native_borrows.md#build-admission-and-diagnostics)

This fresh full report is separate from retained lock acceptance. The lock
keeps admission-claim and external-realization callable rows, external
supplies, dangerous capabilities, terminal permissions, accepted restricted
build requests, compiler identity, and occurrence-scoped semantic binding
inputs (schema/selected-plan digests and explicit permission rows, not a full
provider review snapshot). Full-row meaning stays in the lock for those risks,
while other API, provider, representation, dependency, and symbolic-demand
findings remain fresh audit output. Comparing acceptance neither reconstructs
an old compiler report nor compiles old source.

Install and update audits separate product/runtime findings from build-host
actions. Before any restricted build action, derive its request from the
checked build closure—including transitive helpers and dependency build
activations—showing originating package, dependency path, operation, logical
scope, bounds, profile/target, and accepted-versus-candidate delta. Keep
suspicious changes and unchanged-authority source edits visible for code audit;
only explicit project decisions accept blocking requests.

That pre-execution report is never a complete final product review. When
further findings depend on unaccepted execution, mark them unavailable/pending
and follow [restricted-build acceptance](acceptance.md#restricted-build-acceptance).
An audit must never run the action it is asking the owner to approve, and an
inspection command grants no new authority. Even with existing acceptance,
restricted evaluation still needs actual executor grants. Final
generated-source and product findings are checked independently.

Unknown authority, unresolved boundary ownership, omitted transitive effects,
and unsupported proof forms reject instead of becoming empty rows. Generic
obligations stay explicit until substitutions can be checked. Only the
consuming project's acceptance resolves blocking changes; dependency acceptance
never supplies that decision.

Derive each fact from the earliest coherent compiler-owned representation that
establishes it, then join them after checking succeeds. Typed or resolved state
may own structural identity; checked facts own acceptance, effects, proof
validity, witnesses, and assumptions. A preliminary pass may discover consumer
bindings needed for final checking, but only final findings enter comparison—
this is input resolution, not a trust distinction between two results of the
same process.

Projection is collection, not a new public IR stage; compiler-private joins may
evolve with the compiler. Neither format stability nor another consumer
justifies adding an IR. Later validation may re-check a useful invariant without
making that later representation the sole legal source.

## Critical service audit policy

Report [Declassification](../language/effects.md#declassification) through
the ordinary reach inventory and deltas, including releases in dependencies
and declared opaque ceilings. Keep inferred release reach distinct from
a wider declared ceiling. This adds no implicit entry to the critical set.

The full report propagates and lists every explicit service reach. Criticality
governs mandatory highlighting and acceptance obligations, not which effects
exist. A provider interface is not critical just because it is a boundary trait
or needs Build selection.

The standard critical set comprises these exact core service identities:

| Area | Critical services |
| --- | --- |
| File contents | `FilesystemContentRead`, `FilesystemContentWrite` |
| File metadata | `FilesystemMetadataQuery`, `FilesystemMetadataMutation` |
| Filesystem names | `DirectoryEnumeration`, `FilesystemNamespaceMutation` |
| Processes | `StandardInput`, `StandardOutput`, `ProcessExit` |
| [Networking](../build/platform_services.md#network-reach) | `Network`, including reach through its boundary children |
| [Hardware](../build/permissions.md#privileged-services) | `InterruptControl`, `InterruptEntry`, `PortIo`, `RootMemoryAccess`, `MachineControl` |

Capability-only declarations may be empty boundary traits and need no provider
just to appear in `reaches`. Match canonical declaration identities (including
ownership), never spelling; a same-named package declaration never gets core
classification. Physical authority classes are still reported independently even
when no abstract core service is declared. `StandardInput` and `StandardOutput`
name designated streams in the source contract, `ProcessInput` and
`ProcessOutput` classify physical target mechanisms, and `ProcessExit`
corresponds to process termination.

Review separates operations that can load a native image from those that can
enter foreign code, reporting both when an operation can do both along with
package, call path, and selected provider. Reading a file, trusting an
artifact's producer, and authorizing an update are distinct findings.
[Native images and foreign calls](../language/effects.md#native-images-and-foreign-calls)

The consuming root can register an exact custom boundary-trait identity:

```omega
Build::audit_service::<MotorControl>(builder);
```

This compiler-owned Build call takes the activation's original mutable Build
value explicitly and adds the identity to the root's critical audit set. It
configures audit policy rather than accepting findings or selecting providers.
Only executed root configuration (or helpers using its delegated Build value)
can add entries; a dependency's build cannot alter the consumer's policy.
Duplicate calls are idempotent, additions take their union, and no call removes
a core or previously added identity. Matching uses normalized reach including
boundary parents. Ordinary traits, strings, and unresolved identities reject.
Registered services remain restrictable via normal service exclusions, and
registration is not needed to exclude them.

Install, update, and explicit review prominently highlight core-critical and
root-registered reach with callable/package ownership, transitive call context,
target/purpose, and accepted-versus-candidate state. For instance, if the root
marks `MotorControl` critical, the default audit highlights every API exposing
it; if `read_status()` gains that reach inside its dependency's `max_reach`,
the audit highlights the change when prior findings exist, or reports current
reach with an unknown delta when no baseline exists. In lock-based acceptance,
new or widened critical findings require project acceptance under normal
comparison rules, while unchanged accepted findings stay visible without
recurring approval. Unregistered custom reach remains in the full report.
Checked-body reach and conservative public ceilings stay distinguishable,
including overdeclaration.

Root audit selections enter exact review and acceptance inputs. Registration
accepts no finding, grants no runtime or build-host authority, and cannot relax
inherited restrictions. Removing a root registration in source is a
review-visible policy change that invalidates reusing prior acceptance. Policy
evaluation obeys pre-effect Build admission: auditing never runs an unaccepted
action to see whether it should be accepted.

Selected mechanisms keep their independent physical-authority classifications
and foreign-supply trust findings: a wrapper cannot hide filesystem writes,
device access, or native borrows. Unknown authority rejects as required above
rather than passing as benign. A checked pure numeric provider gains no service
effect from selection alone, while an opaque numeric provider may still carry a
trust finding.

## Semantic identity

- Package-owned declarations carry exact package ownership, not import aliases
  or unqualified names. Toolchain declarations bind their canonical
  toolchain-relative path and source-byte commitment.
- Generic binders normalize by declared semantic position. Compiler builtins,
  value domains, and layout forms use closed typed atoms rather than nominal
  owners invented from diagnostic labels.
- Public types, applications, and contracts keep full structural meaning.
  Unresolved nominals, malformed canonical values, missing selections, and
  unsupported structural forms cannot encode as exact review identity.
- Constants keep their checked carrier and canonical value, not display
  strings. Closed conformance arguments record implementation declaration,
  ordered arguments, target-trait application, and checked call substitution,
  with no data subject (see
  [data and code independence](../language/conformances.md#data-and-code-are-independent));
  the identity model has no subject slot.
- Contracts and mathematical bundles keep exact subjects, laws, witnesses, and
  dependencies as defined in the [proof contract](../proofs/contracts.md);
  unsupported forms fail explicitly rather than producing partial canonical rows.

Public data includes generic shape, properties, fields/cases/payloads,
relevance, and stable numbered/retired identities. Quotient identity binds the
carrier family and normalized public relation; swapping equivalence proofs does
not redefine the mathematical object, though the proof's assumptions and
selected conformance remain admission evidence. Domain identity covers carrier,
binders, index arguments, checked facts, and closed establishment roles and
routes. Transparent aliases normalize to their exact qualified meaning.

Trait and callable contracts retain lifetime/type/const/static-machine
telescopes, parameter modes/types, result, parents, requirement signatures,
contracts, reach, direct invocations, suspension, blocking, termination, and
progress subjects. Published may-ceilings are not observations of the current
body. Default-realization availability is public contract data; private body IR
is not the evidence format. Source and body edits remain visible even when
these normalized policy values do not change.

## Source explanations

Source locations explain a row without becoming its semantic identity. Record
exact compiler-consumed byte spans under canonical package- or
toolchain-relative UTF-8 paths. Changed-row conflicts bind the exact old and
new locations displayed. Capture each location with its declaration or authored
occurrence before lowering erases that link—never reconstruct it from reduced
names, diagnostic text, fingerprints, or a later scan.

Generated declarations keep their real derivation origin, and compiler-derived
facts carry a closed reason with no invented source location. Canonical sorting
keeps semantic rows and explanatory custody paired. Missing, duplicate, or
contradictory custody rejects.

## Distinct evidence roles

For each public callable and build machine, separate the published reach
ceiling from checked-body transitive reach and its preselection concrete base.
That base omits unresolved installation-selected upper bounds and is not
final-provider evidence. Bodyless supply uses an explicit no-checked-body case
rather than copying its ceiling. Checked supply requires a body; accepted,
requirement, and external supply forbid one; boundary supply may have an
adapter. Underdeclaration rejects, while dangerous overdeclaration shows up as
audit-recommended slack with exact callable/service ownership rather than an
invented body observation.

Under [optional reach ceilings](../language/effects.md#declarations), omitting
the clause on a checked body requests inference, while an explicit empty clause
is a zero-service bound. Preserve that distinction in public signatures,
comparison rows, and diagnostics. An unannotated public API still publishes its
complete checked summary, and an explicit ceiling stays visible beside its
derived reach. Boundary requirements must state explicit ceilings (including
empty), and an opaque provider never gains inferred-body evidence. Editing an
annotation neither hides transitive demand nor grants manifest permission.

For [static callback reach](../language/effects.md#static-callback-reach-dependencies),
record whether the originating non-boundary requirement defers to selection or
declares a finite ceiling (including empty). Review generic APIs with their
fixed service contributions and exact machine/member projections, and review
closed uses after substitution. Switching a policy from empty to open is an
interface change even when every currently selected implementation reaches no
services.

Review each standalone bodyless `boundary machine` as an assumption, including
a result with no `ensures`. A provider requirement alone grants no assumption.
Keep the complete published envelope as a distinct trust finding. Authority establishment, provider guarantees, executable mechanisms,
assumptions, and ABI compatibility are independent axes. Core and physical
classifications come from compiler-owned metadata on exact identities, never
package-controlled names. Custom critical-service additions come only from the
root audit selections above and never reclassify physical mechanisms.

<a id="review-unused-generic-native-binding"></a>

Every evaluated package-owned native binding intent—including private or
runtime-unselected rows—gets its own executable-supply trust row. Its
self-contained key records target, immutable supplying package, pinned calling
policy, normalized locator, and authored selection/evaluation provenance; for a
concrete binding, it also includes the exact requirement application and
signature, even if unused. The row records the mechanism and admitted foreign
promise. When Build binds a generic native import with no concrete use on the
audited target, report its generic declaration, signature, and unbound
parameters as unused and let an otherwise valid package finish auditing (for
example, an unused `WideCharToMultiByte` binding keeps its generic buffer
capacities). Each distinct tuple a caller instantiates needs a checked calling
plan and review of its concrete supply before execution, with no synthetic
forwarding machine identity. Untaken Build calls emit no binding
row, and unresolved product references must close before product admission.
Ordinary trait implementations, boundary-trait implementations, and operator
overloads are distinct requirement roles; disclosing a provider neither selects
it nor proves it satisfies the contract.

Provider selection, representation availability/selection/demand, and supplied
terminal permissions are distinct facts. A grant does not prove a mechanism ran
or was admitted by the target, and compiler-derived demand does not prove
complete physical coverage. See
[provider selection](../build/provider_selection.md),
[opaque representations](../build/opaque_representations.md), and
[boundary realization](../terminal-psi/boundary_calls.md).

Terminal/native evidence is required for claims about emitted execution,
externally supplied code properties, lowering/ABI guarantees, native resources,
or profiles demanding final-code replay. Ordinary source installation does not
need native emission once review facts are established. A row lacking Terminal
evidence makes no Terminal claim, and a generic completeness bit cannot replace
that distinction. A project may accept a disclosed assumption, never an invalid
proof.

Recheck acquired content and candidate/project identity before publication.
Build-generated source belongs to the checked candidate and stays in custody
through use. Compiler transcripts, replay records, and proof evidence caches are
not lock acceptance.

Source contracts whose proof goals are supported but unprovable from stated
premises reject in Psi checking before package review or policy decisions. A
required goal form the prover has no rule for reports `Incomplete` under
[unproved goal form publication](../build/compiler_request.md#unproved-goal-form-publication);
exhausting a named proof-search provision also reports `Incomplete` under that
provision's code. Neither outcome allows publishing a checked artifact. Every
normal return—including a tail call to another machine—must satisfy the
caller's guarantee. Accepted axioms remain disclosed assumptions; project
policy cannot make an invalid proof valid.

An arithmetic entailment engine's stand-down is not a final verdict: the
checker can still prove the guarantee via another route, such as transparent
mathematical definitions or ordinary proof evidence. Source contract checking
owns those engine-local questions; package review does not re-ask them.

Reports separate mechanical checking from admissions and from
producer/signature/audit metadata. A signature records custody, not review
quality; a kernel proves only its exact checked logical claim. Reading pathname
bytes from the compiler executable path does not identify the loaded compiler image and
enters none of package review, lock, conflict, cache, or admission identity.
Compiler input identity instead combines the build-produced digest embedded in
the compiler with the selected toolchain library content. Review preserves that
identity across checking and rechecks it before proposing a lock. Under
[compiler storage](../build/compiler_storage.md), review results are not cached
across invocations—only lock acceptance and any pending review transaction
persist. This identity invalidates stale inputs without attesting compiler
trust or audit quality.

## Target-dependent public identity

A public constant or type application depending on sealed target semantics or a
selected realization keeps that exact dependency, not just its folded value.
Independent artifacts compose only with compatible applications. Adding,
removing, or changing a public dependency breaks API compatibility even when
all current targets happen to fold to the same scalar. Private dependencies
instead change content/target identity and require rebuilding or relinking.

Diagnostics preserve producer/consumer closures and the origin chain across
aliases, constants, generic applications, and plans. Target selection picks
declarations; it cannot splice fields or cases into an existing nominal type.
Different field sets need distinct ABI schemas behind a portable requirement,
whereas different sizes, offsets, padding, and alignment of one schema stay
layout facts.
