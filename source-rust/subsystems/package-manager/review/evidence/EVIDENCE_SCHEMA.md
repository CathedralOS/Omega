# Omega Package Evidence Schema

This reference lists the record kinds, wire tags, and versions of the package
policy encoding. The retired whole-package review encoding, its canonical rows,
recovery envelope, and ledger were removed; package review reads only the policy
baseline and its components. Any "review" version below refers to that retired
encoding and fixes no current bytes. Proof-interface sections follow
[source proof contracts](../../../../../wiki/spec/proofs/contracts.md). Readers
must reject unsupported versions.

This documents the encoding and its limits, not a certification requirement for
installation. The lock stores pins, the graph, compact compiler-derived risk
acceptances, and project decisions, trusting whoever lands it. Compiler proof
and reach checks and native artifact validation stay independent of
installation.

A selected-provider service method encodes each routed domain membership as a
counted path followed by its domain identity. Tag 4 marks a membership required
on entry; tag 5 marks a membership promised on that input on normal return. Both
precede the little-endian `u32` runtime parameter ordinal, followed by field
(1), case (2), or fixed-index (3) projections. Paths with only projections
(including empty) keep the normal-result encoding. Service validation checks the
ordinal against the method's parameter count and requires a result for each
normal-result row.

Whole-package baseline version 76 adds returned-borrow origin tag 3 for public
trait requirements whose lifetime reaches inside an input or result. Each group
stores its possible inputs and the result paths they support. An input names
the structural parameter, access mode, and either its referent or a stored
path. A path is an ordered sequence of field or case identities, array element
families, referents, or fixed indices. Changing a sibling field or an input's
access changes the reviewed trait row. Whole-parameter origins keep tag 1 and
their existing row bytes. Earlier baselines cannot publish tag 3.

Whole-package baseline version 72 (and selected-provider component version 36)
stores an applied provider's full static arguments on
`provider_type_declaration` using tag 2 followed by the provider declaration and
its canonical `static-application(...)` identity. Unapplied providers keep their
nominal encoding and earlier row versions.

Whole-package baseline version 42 stores service applications in reach,
synchronous entry, installation, and permission rows: checked declaration plus
normalized receiver (including static and lifetime arguments). Earlier baselines
keep nominal identities, and only rows containing an application bump to the new
row version (standalone callable 20, selected-provider 29, terminal-permission
16).

Whole-package baseline version 41 records carried nominal types by supplier,
declaration path, supplier source digest, and public/private exposure. Earlier
versions cover only original declaration dependencies.

Whole-package baseline version 40 adds the public type-alias inventory (binder
positions, conformance bounds, and normalized expansion). Older baselines omit
it. Each alias gets its own public interface row and grants no permission.

Whole-package baseline version 39 records the provider application a Build
accepted. Selected-provider component version 28 encodes it as tag 2 plus the
optional canonical static application, with the containing plan identifying
provider, package, and target. Targets without application grants keep version
27 and prior lock rows; baselines 37 and 38 remain readable.

Whole-package baseline version 38 adds `structural_parameter_positions` (a
zero-based `u32` sequence of source positions) after each public trait
requirement's return type. Returned-parameter borrows and parameter domain
qualifications index this list. Version 37 omitted it and keeps its original
bytes when no index requires the list; version 38 public trait rows name version
38 in their header while keeping version 37 framing elsewhere.

The external-supply component uses `OMEGA-EXTERNAL-SUPPLY-POLICY` version 7 (max
4 MiB). It keeps callable and requirement coordinates, all eight binding
alternatives, all four foreign-locator forms, target, and producer identities,
omitting evaluator accounting, schema markers, closure/materialization digests,
and reconstruction receipts. It uses normalized policy signatures instead of the
lossy legacy review signature: results are optional, static machine contracts
keep typed crash guards and full progress routes, and trait requirements keep
actual lifetime arguments plus their equality partition. Nested encoding changes
bump the component version. Typed recovery restores signatures, contracts,
facts, and expressions and checks exact re-encoding without rebuilding compiler
artifacts. Normalized bindings keep versioned target-profile identities from
checked evaluation rather than deployment names or CLI aliases. Limits: 65,536
list/recursive entries, depth 128, 4 MiB per field, and 64 MiB requested
vector/string/box storage (including scratch, excluding allocator overhead);
callers may tighten but not raise limits. The full baseline embeds this
component while the lock stores only risk-bearing rows beside pins and
decisions.

`OMEGA-PACKAGE-POLICY` version 13 combines the full inert baseline under those
same aggregate limits: package, target, public API (traits, conformances,
domains, consts, operators, data), callables, selected providers, terminal
permissions, representation, external supplies, dangerous capabilities, slack,
semantic dependencies, and D29 applications (symbolic demands, closed
implementations). Child components share the enclosing writer/reader without
nested envelopes or budget resets. Callable component version 11 adds an
optional `spelling` (closed operator-token tags) after `supply` to record public
token binding independently of named-call identity and selected operator
implementations; adding, removing, or changing the token changes the callable.
Trait requirements already store their spelling. Callable version 5 and baseline
version 6 reject rather than defaulting or reconstructing the missing field.

After `declared_service_reach`, each callable carries `service_reach_dependency`:
duplicate-free ordered concrete nominal services and ordered `u32` parameter
ordinals in its full static list. Each ordinal must name an existing nominal
machine contract (keeping trait and requirement identities) in versions through
callable 23 and baseline 77. Capture checks dependencies against independent inference; recovery
validates scope and canonical re-encoding, not compiler derivations. Callable
version 3 and baseline version 2 reject rather than inventing missing
dependencies.

Callable version 23 and baseline version 77 add a sequence of selected record
members after the machine parameter ordinals. Each member records its static
parameter ordinal, declaring trait, portable trait application, requirement
declaration and ordered method arguments. Changing which method a generic body
invokes changes its callable comparison row even when both implementations
currently reach the same services. Earlier baselines retain their layout.
Standalone callable components and comparison rows use the earlier layout
when they contain no selected record members.

Callable version 24 and baseline version 78 also allow a direct callback
ordinal to name a structural machine contract with no static or lifetime
arguments of its own. The binder publishes its complete signature, including
whether its service ceiling is open or explicitly empty. The earlier formats
continue to encode rows that only use their original dependency kinds.

Calling, terminal-permission, and representation components are
version 8; selected-provider is version 10; external-supply is version 7.
Calling applications and service signatures keep a supplying-application
lifetime count and the root trait's explicit lifetime coordinates, ordered as
root binders, supplying conformance binders, then requirement binders. Regions
shared between a trait lifetime argument and a supplied type keep the same
coordinate; uninstantiated services have no supplying binders and keep the
identity map. Older components reject rather than guessing omitted scopes.
Signatures also preserve exact nominal case membership via contract-expression
tag 22 (recursive subject plus exact nominal case, with no RHS value or operator
selection). Conformance and physical-calling schemas remain version 1, and
existing expression tags keep their encoding. Unknown versions fail without
guessing. Source pins, graph edges, and decisions belong in the lock envelope;
compiler proofs and source tracking are not policy identity or substitutes for
fresh checking.

Domain establishment routes keep checked-requirement tag 0 and
boundary-requirement tag 1 (with trait and requirement identities) and add
exact-machine tag 2 (package owner plus normalized callable identity including
overload shape and attached owner). Canonical ordering sorts by kind and
payload. Public exact-machine routes survive binary and text recovery. Private
issuer catalogs keep the same payload without publishing ordinary consumer API;
their source occurrences stay public authorization metadata under ordinary
ownership, dependency, and visibility checks. Recovery validates inert encoding
only and grants no qualification permission.

Structural predicate paths keep field tag 0 and case tag 1 (string payloads) and
add fixed-index tag 2 (little-endian `u64`). Indexes are numeric coordinates,
not names; old decoders reject tag 2 and old envelopes fail recovery. Recovery
checks framing and preserves coordinates without reconstructing array
declarations or granting projections.

Text format version 1 starts with `omega_package_policy_text 1` + LF, names the
binary format and baseline schema, and encodes `field <name> { ... }`,
`record <name> { ... }`, `sequence <count> { item { ... } ... }`,
`option none`, `option some { ... }`, and `tag <variant> <byte>` (static names
use lowercase ASCII, digits, and underscores). Numeric primitives use explicit
widths and decimal spelling; plain computational integers use primitive type tag
13 plus signedness with no width; booleans use `true` or `false`. Strings and
bytes use quoted ASCII with `\"`, `\\`, and lowercase `\xhh` escapes, preserving
UTF-8 losslessly. Digests are 64 lowercase hex digits. Indentation is two spaces
per scope, every line ends in LF, and traversal defines field order. Recovery
rebuilds the binary scalar stream, runs typed recovery, and checks exact
streaming text rerender—labels and framing are validated grammar, not comments.
Limits: 32 MiB text, markup depth 1,024, plus the existing 4 MiB binary, 65,536
elements, 128 semantic depth, and 64 MiB owned-storage caps (rebuilt binary
capacity is charged up front; verification allocates no second text buffer). It
adds no proof, acceptance, or replay fields.

Normalized audit rows use version 2 (independent of legacy review row 96):
binary starts with `OMEGA-PACKAGE-POLICY-ROW` + NUL, text starts with
`omega_package_policy_row_text 1` + LF. Each row binds row/baseline schemas,
package, target, kind, initial/update decision classification, audit
classifications, full policy value, and a semantic key naming the compared
declaration or application (not a report index). Only explicit risk requirements
need approval initially or on update; ordinary API changes do not. Closed kinds:
header, seven public declaration families, callable, selected-provider
association (plans, families, and closed D29 implementations kept together to
preserve plan links), terminal service and permission, representation
(target, declaration, availability, selection, demand), external supply,
dangerous capability and slack, semantic dependency, and symbolic boundary
demand. Duplicate kind/key pairs fail. Row text is not a whole-baseline recovery
envelope. Projection limits: 65,536 rows, 128 MiB row-table/buffer storage,
1,048,576 sequence/recursive entries across sizing and writing, semantic depth
128, and per-row caps of 1 MiB key, 4 MiB binary, and 32 MiB text (callers may
only lower caps). Sizing and charging happen before allocation, and one budget
can span both compared graphs (excluding allocator overhead and borrowed policy).

Baseline version 79 adds a public mathematical definition inventory after type
aliases. Each row (tag 29) records its package-owned declaration, the ordered
parameter types, the declared result type and its checked source expression.
Names in the expression refer to parameters by position. Changing a parameter
name preserves the row, while changing the body or a type changes it. Baselines
through version 78 keep their original encoding.

## Current capture support

[The V1 capture implementation](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/source-rust/subsystems/package-manager/review/evidence/v1-product-capture/capture.md)
explains how capture tracks source/declaration ownership and joins nominal
structure. The table below lists current support; supporting a declaration does
not imply its application, executable call, or native lowering works.

### Contract expressions and applications

| Form | Current identity and checks |
| --- | --- |
| Pure call / member path | One public-interface selection joined to the checked owner environment: receiver ordinal + qualified case/field chain, or optional receiver, entry target, and arguments. No global-name fallback; helper bodies stay source-content identity. |
| Contract static argument | Selected callee list/category: concrete type, canonical const, caller binder ordinal, or machine entry. Recursive generic data keeps checked base/list and caller lifetime ordinals; forwarded binders rejoin caller categories. Nested machine applications and general math arguments remain unsupported. |
| Generic binder | Zero-based ordinal into one static list: a trait's parameters then the requirement's; all other declarations start at their first parameter. Traits have no implicit subject binder, and type identities spell ordinals as `type-parameter:N`. Out-of-range or wrong-category ordinals fail recovery. |
| Byte literal | Typed decoded octets with no invented text encoding; escape-equivalent spellings match. |
| Array literal | Ordered recursive elements; any unsupported child fails the row. |
| Record/case constructor | Qualified data, case, fields, and recursive values sorted by semantic field identity. |
| Nominal case membership | Recursive subject and qualified case classifier joined to the checked type and membership selection—distinct from equality, construction, or operator overloads. Recovery keeps identity without rebuilding foreign declarations or granting proofs. |
| Index/range | Public-interface operator occurrence, builtin/declared meaning, collection, index/endpoints, and inclusive-end bit. |
| Cast | Operand, target, arithmetic policy, qualified domain/arguments, and value/recast form; no private domain exposure in public contracts. |
| `zero_value<Value>()` | Qualified/alpha-normalized observed type, not layout bytes or a checker verdict. Quotients stay outside this contract. |
| Collection length | Exact `length` selection on fixed array/slice after checking for an actual nominal field; package fields keep their owner. |
| Unary `!` / `~` | Authored operator finalized to checked builtin meaning before projection. |
| Byte predicates / builtin functions | Closed predicate or fixed root builtin slot/kind; same-spelled user declarations stay nominal; malformed receivers, static args, or joins fail. |
| Named operator call | Operator resolution and authored occurrence; static namespaces are not value receivers; target or reference-argument drift fails. |
| Explicit mutable/write-only reference | Access mode, projected target, and declared parameter type. Implicit shared borrows use receiving type and target without fabricating an explicit node. |
| Atomic load | Recursive loaded value and closed ordering (`NoOrdering`, `Receive`, `GlobalOrder`) with no result wrapper. Stores, RMW, swap, CAS, invalid ordering, and type drift fail. |
| Float literal | Checked `f32`/`f64` format and IEEE bits anchored by typed operands or result contract; no decimal display or untyped literals. |
| Computed-receiver member | Receiver in closed expression vocabulary; finalized member selection rejoins the typed declaration and case identity. |
| Collection view | Shared/mutable slice, text view, or bytes: call selection, intrinsic fact, and owner/type derivation must agree; lookalikes stay nominal. |
| Named scalar const | Public static-argument selection, checked declaration/type, and canonical integer or compiler-owned Boolean value. |
| Named structured const | Acyclic monomorphic record/pure sum built from integers, Booleans, literal fixed arrays, and the same cohort, re-validated against its declared type. Top-level arrays, generic/recursive types, private selections, and name spoofing fail. |
| Closed conformance argument | Owner, fact, call occurrence, static ordinal, and full application; recloses selection and checks declaration, ordered arguments, subject, and target-trait application. Keeps type args, integer consts, caller const binders, and supported public consts. Target-trait list stays type-only; lifetime, machine, and general math arguments remain unsupported. |

Missing, duplicate, redirected, or stale selections fail. These forms record
checked public facts without widening what the checker accepts; adding a review
row never admits executable projections or nested executable machine
applications. Contract/bundle migrations must preserve exact occurrence,
substitution, law/member, and proof joins.

Nominal membership capture runs Psi's exact type validator with the real
machine/state owner, declaration subject, or parameter list. Nested
static-machine guards allow direct, borrowed, field, and builtin-index subjects
without inventing an executable receiver; same-spelled parameters from other
signatures cannot match. Reserved `result` rejoins its authored postcondition
and owning machine's return type (not another machine or shadowing parameter);
result field paths keep that root and declaration field coordinates, checked
against semantic dependencies and member selections. Domain predicates bind
`self` through their declared type, and data invariants bind fields through
their nominal declaration, rejoining authored occurrences and definition
evidence without an executable owner. Projected subjects through indexes, case
payloads, or unsubstituted generics still need separate tracking. Legacy
`proposition` declarations stay under
[proof-contract migration](../../../../../wiki/spec/proofs/contracts.md#delivery-obligations)
without expanding the retired syntax. Declared indexing requires its exact
application result rather than an assumed element type.

Crash predicates are upper-bound guards, not proved requires/ensures facts.
Projection checks the rederived crash capsule, declaration selections, and
operands without requiring proof-place dependency rows (omitted for guards).

Structural runtime-requirement scalars encode wrapping, saturating, and trapping
conversions as tags 11, 12, and 13 (target primitive + recursive operand) and
representation views as tag 14 (keeping bit reinterpretation separate from
numeric conversion). Operands keep their source type, and neither capture nor
recovery proves a trapping expression returns normally. Tag 15 encodes a
collection's entry-parameter ordinal and structural path (live extent, not
capacity: elements for element views, bytes for byte views/fields). Tag 16
encodes entry ordinal, collection path, first index, inner indices, element
path, and primitive result type, keeping each index's bounds check instead of
flattening to an offset. Compiler-local storage handles cannot encode as entry
parameters. Callable validation checks scopes recursively across selectors and
rejects private locals and assignment-only indexes. Recovery keeps shared limits
and stays inert. This vocabulary versions review 138, rows 96, callable 8, and
baseline 9. Not every written requirement reaches these tags yet: Psi 05 entry
normalization currently declines indexed reads, nonempty-path lengths, policy
casts, and representation views (whole-view entry lengths pass;
membership-derived requirements use a separate producer; `CRASH-CONTRACT` tracks
general entry normalization). Capture never invents omitted trees.

Outcome-specific guarantees keep result-data/case identity and canonical facts
tied to their guarded owner; order does not matter, moving a fact across cases
does, and they never collapse to unconditional postconditions. Non-crash public
operator facts rejoin one operator owner row, and operator crash tables must
match fresh derivation (including crash-free entries), with sorting/deduping
preserving guards.

Public consts keep their declared type and canonical value even when unused.
Public operators keep overload coordinates, boundary status, fixed spelling,
signature, and contracts regardless of uses. Whole public conformances keep
visibility, normalized lists, subject, trait application, and inherited
requirements; member bodies/states and inline/reference/default choices stay out
of identity while still validating signatures and laws. Requirement-local
satisfiers and grouping aliases do not become whole conformances. Explicit and
inferred selections preserve visibility and direct-dependency rules. Public
conformance target lifetimes index the public conformance list with arity/scope
checks and substitution; exact-requirement implementation edges keep raw machine
ordinals privately and expose first-occurrence equality partitions in
target-trait order for legacy identity (repeated arguments allowed; private
renames, reorders, or unused binders leave the partition unchanged). Complete
policy signatures keep actual lifetime arguments alongside the partition.

### Operator realizations and D29 applications

Checked implementations rederive signature-directed selection and structural
equality/`&&` contract checks. Crash refinement groups by cause and substitutes
parameters: every provider route must belong to the operator route set
(unconditional operator routes allow any provider route for that cause;
unconditional provider routes require an unconditional operator route). Omitted
causes narrow; added causes or stronger routes fail. This is structural
containment, not a general implication prover. Outcome-specific operator
contracts remain unsupported until refinement rules exist.

Supported local fixed-token checked adapters cover binary arithmetic/comparison
and two-operand indexing using the same overload coordinate as named calls.
Range, unsupported arities, lifetime/static-machine applications,
bodyless/external generic implementations, and unsupported aliases fail. Checked
type/const-generic declarations keep both positional lists with exact categories
and const types; provider type-property bounds may weaken but not strengthen the
requirement. Declaration records do not prove coverage.

Concrete applications have four distinct role payloads:

- Monomorphic checked bodies: overload + empty application, selected-plan
  identity, implementation machine/entry state, and checked machine-contract
  digest.
- Type/const checked-body applications: ordered type/const arguments, selected
  plan, generic template, concrete machine/state, specialization digest, and
  contract digest (derived from operands by alternating helper and provider
  specialization to a local fixed point while keeping the generic API intact).
- Monomorphic compiler intrinsics: checked use, selected plan, requirement,
  matching origin, and closed execution identity (no fabricated checked-machine
  contract).
- Producer-side symbolic demands: public callable, operator-overload coordinate,
  requirement identity, authored locations, and direct operator-to-callable
  type-binder map (named type-only uses only; private, nested symbolic, const,
  lifetime, machine, fixed-token, and statement forms are unsupported).

Applications deduplicate only on full equality while keeping all authored
locations. Missing, open, or substituted applications, stale specialization, and
category/type drift fail. Foreign symbolic substitution, unsupported Terminal
continuations, and native coverage remain downstream work; no role claims
acceptance, an audit, or full reachability from a provider assertion.

The closed intrinsic set covers builtin functions, ten primitive float binary
ops across both formats, named-float negation, and conversions (with
source/target/domain); primitive float execution also requires the fixed token.
Generic external operators cannot publish as executable templates without a
consuming catalog entry or application replay.

### External executable supplies

Each external key is self-contained: signature, lifetime/static lists, parameter
modes/types, result, and one tagged trait, operator-overload, or top-level
requirement application. Authored aliases stay separate key fields rather than
renamings. Public/private and selected/unselected leaves stay disclosed.
Missing/duplicate supplies, malformed payloads, detached table-field types, or
requirement/plan drift fail.

Top-level external requirements support type, const, static-machine, and
conformance-bound lists under fresh recursive refinement. Type-property bounds
may weaken but not strengthen; const types and positional uses stay exact. Every
provider conformance demand matches a distinct requirement demand (evidence
presence, subject ordinal, trait, application, lifetimes, structural args),
ignoring only local evidence-binder numbering while keeping both full lists in
identity.

Under the Build-owned native-binding contract, evaluated imports require a
bijection between typed native-binding intent receipts and the evaluated binding
table (including private/unselected rows), retaining requirement/application,
target, immutable supplier, calling policy, atomic locator, and selection/eval
origin—neither a `via` span nor a synthetic forwarder is an identity anchor.

Native binding rows use tag 0 (monomorphic) and tag 1 (closed generic
application), each with one checked plan. Baseline version 67 adds tag 2 for a
generic import with no concrete application on the target: authored callable,
signature, named unbound parameters, selected policy (or target default), source
occurrence, evaluated import digest, and empty calling-plan list. Concrete
caller tuples each get their own row; older concrete rows keep their encoding.

The materializer still captures typed `via` expressions and bodyless
declarations as legacy migration work under `BUILD-OWNED-NATIVE-BINDINGS` in
[the task board](../../../../../TASKS.md#priority-human-set-only), not an
alternate binding API; migration must bump schema identities rather than
reinterpreting old records. Legacy review kept target, locator, producer,
evaluator metrics/results, materializer metadata, and digests; normalized policy
intentionally omits those execution receipts. Atomic locators keep all four
forms, including Mach-O install-name plus dyld symbol.

Known Linux boundary intrinsic rows keep distinct exit-process and write-byte
identities; package/toolchain, declaration, signature, conformance, plan, and
target-origin joins precede physical lowering. Targetless inferred rows cannot
close physical execution. Neither Unit return nor a nonreturning provider proves
semantic terminal completion (owned by
[Terminal observations](../../../../../wiki/spec/terminal-psi/observations.md)).
The write-byte native path binds scalar source and syscall span for constants
and preceding internal Unit-call homes; incoming parameters still need an ABI
ledger. These are execution limits, not package-review rules.

### Selection, permission, and representation rows

Selected-provider rows keep published and checked implementation reach; grants
join a selected plan by strong identity and keep authored build tracking.
Compact fingerprints and selector strings are not acceptance identity. Explicit
operator families record family, provider, target, authority, full declaration
coverage, and coordinate-to-plan mapping; individual choices never imply a
family.

Terminal-permission rows keep exact service, schema identity, requirement, and
permitted classes. Consumer-policy origin never implies self-granted permission,
nor does a grant prove an exercised or admitted mechanism; transitional broad
summaries grant nothing.

Representation records distinguish four cases:

- Unbound package-owned opaque declaration.
- Public producer availability: opaque, named conformance to the compiler
  interface, and checked public carrier (no consumer choice or ABI claim).
- Selected inert semantic-copy application: re-read controlling selection,
  structurally copyable carrier graph, conformance, and selection digests (no
  native-copy or use claim).
- Actual by-value consumer demand: target-closed requirement application, full
  shape graph, opaque occurrences/paths, validated placement, calling policy,
  and selection/boundary-plan identities.

The selecting package owns its selections and demands even for foreign opaques.
Unused or reference-only choices create no by-value demand. Capture records
shape roots during materialization instead of guessing from equal layouts.
Representation changes recommend audit without claiming native verification; see
the [representation contract](../../../../../wiki/spec/build/opaque_representations.md).

### Non-executable quotient rows

The non-executable quotient path reruns the transactional extractor, checks
batch equality, and selects a nonempty requested-package subset of public total
faithful `define` or transport-backed `lift`. Rows store callable/application
identities, positional relations, theorem roles/applications/contract positions,
eligibility, the representative-ordered runtime argument map, and full result
flow (result-statement coordinate, immutable-alias depth, and for finite
forwarding machines: state count, result-state position, and forwarding edges).
Source tracking points to the authored public operation, not synthesized calls.
Congruence-only lift, closed literal args, generic/private/unselected/wrong-package,
or drifted batches remain unsupported, as do executable quotient requests. This
row does not finish the mathematical-proof migration.

## Retired proposition bodies and witness records

Public proposition body tags `1` (witness) and `2` (transparent formula),
proposition-application evidence tag `1`, and
proposition binder-value tag `3` are retired. Recovery rejects them with
`RetiredVocabulary`; their tag numbers are not reused. Current applications keep
the fact-only evidence marker `0`. Callable contracts keep an absent witness-lane
marker for byte compatibility, and recovery rejects a present lane or a named
`requires` binding. Names on `ensures` remain guarantee selectors. Trait
conformance interfaces retain their ordinary validation and encoding.
