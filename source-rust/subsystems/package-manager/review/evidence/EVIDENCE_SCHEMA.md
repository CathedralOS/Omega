# Omega Package Evidence Schema

This file lists the fixed record kinds, tags and versions of the package
policy encoding, keeping the crate README short. The whole-package review
encoding, its canonical rows, their recovery envelope and the obligation ledger
were removed; package review reads only the policy baseline and its components.
Each "review" version below is from that retired encoding and fixes no current
bytes. Proof-interface sections follow the
[source proof contracts](../../../../../wiki/spec/proofs/contracts.md). Readers
must refuse an unsupported encoding version.

This is the current encoding and its limits, not a requirement to certify
installation. The ratified lock records pins, the graph, compact
compiler-derived risk acceptances and decisions, trusting whoever lands it.
Compiler proof/reach checks and native artifact validation are independent of
installation.

A selected-provider service method records each routed domain membership as a
counted path followed by its domain identity. A membership required on entry
starts with tag 4. A membership promised on that input after normal return
starts with tag 5. Both tags precede the same little-endian `u32` runtime
parameter ordinal. The remaining entries are field (1), case (2) or fixed
index (3) projections.
A path with only projections, including the empty path, retains the existing
normal-result encoding. Service validation checks the ordinal against the
method's parameter count and requires a result for each normal-result row.

Whole-package baseline version 72 (and selected-provider component version 36)
records an applied provider's complete static arguments on
`provider_type_declaration` using tag 2 followed by the provider declaration and
its canonical `static-application(...)` identity. Plans with unapplied providers
keep their nominal encoding and earlier row versions.

Whole-package baseline version 42 records a service application in reach,
synchronous entry, installation and permission evidence. An applied service
stores the checked declaration and the complete normalized receiver, including
its static and lifetime arguments. A previous baseline retains its nominal
identities. Only rows that encode an application use the new row version.
Standalone callable, selected-provider and terminal-permission policies use
versions 20, 29 and 16 respectively when they contain an application.

Whole-package baseline version 41 records a carried nominal type by its supplier,
exact declaration path, complete supplier source commitment and public or private
exposure. Earlier versions support only their original declaration dependencies.

Whole-package baseline version 40 adds the public type alias inventory, including
checked binder positions, conformance bounds and the normalized expansion. Older
baselines omit this field. Each alias has its own public interface row and adds
no permission.

Whole-package baseline version 39 can record the provider application a Build
accepted. Selected-provider component version 28 records it as tag 2 followed by
the optional canonical static application. The containing plan identifies the
provider declaration, package and target. A target whose plans have no application
grants keeps its version 27 component encoding and its previous lock row. Versions 37 and 38
of the whole-package baseline remain readable.

Whole-package baseline version 38 adds `structural_parameter_positions` after
the return type of each public trait requirement. It is a sequence of `u32`
source positions, indexed from zero. Both returned-parameter borrows and
parameter domain qualifications index this sequence. Version 37 omitted it.
Its public trait rows keep their original bytes when they contain no index
that needs the list. Public trait rows from version 38 name that version in
their header. Version 38 kept the version 37 framing for all other rows.

The separate external-supply policy component uses
`OMEGA-EXTERNAL-SUPPLY-POLICY` version 7, at most 4 MiB. It keeps the
complete callable and requirement coordinates, all eight binding alternatives,
the exact four foreign-locator forms, the target and the producer identities. It
leaves out evaluation accounting, evaluator/materializer schema markers,
closure/evaluation/materialization digests and reconstruction receipts. Its
signature and requirement encoders use normalized policy signatures, not the
lossy legacy review signature. Results are optional, static machine contracts
keep typed crash guards and full progress routes, and trait requirements keep
actual lifetime arguments as well as their equality partition. Changing a
nested encoding also bumps the policy component version. Typed recovery
restores the complete nested signature, machine-contract, logical-fact and
expression vocabulary and checks that it re-encodes exactly, without rebuilding
compiler evidence. Normalized bindings keep the exact versioned target-profile
identities from checked evaluation, not deployment names or CLI aliases. Writer
and reader allow 65,536 total list elements plus recursive entries, and depth 128. Recovery also limits each field to 4 MiB and requested
vector/string/box storage, including canonical comparison scratch, to 64 MiB;
callers may lower these limits but not raise them. Allocator overhead is excluded. The complete policy baseline below includes this component; the
manager keeps only exact risk-bearing rows beside source pins and accepted
decisions. This component changes neither the full-review schema nor any
compiler validator.

`OMEGA-PACKAGE-POLICY` version 13 composes the full inert package baseline under
those same aggregate ceilings. Its field order is package, target, public API
(traits, conformances, domains, consts, operators, data), callables,
selected providers, terminal permissions, representation, external supplies,
dangerous capabilities, slack, semantic dependencies, and D29 applications
(symbolic demands, closed realizations). Child components share the enclosing
writer/reader directly; they do not embed component envelopes or reset budgets.
The callable component is version 11. After `supply`, each callable retains an
optional `spelling` using the closed operator-token tags. The same declaration
field is present in full-review callable rows. It records the declaration's
public token binding independently of its named-call identity and of selected
operator realizations; adding, removing or changing the token changes the
retained callable. Trait requirements already retain their own spelling.
Callable version 5 and baseline version 6 reject rather than reconstructing
this missing field from a name or defaulting it to absent.

After `declared_service_reach`, each
callable carries `service_reach_dependency`, containing ordered concrete
nominal services and ordered `u32` parameter ordinals in its complete static
telescope. Each ordinal must select an existing nominal machine contract,
which retains its exact trait and requirement identities; structural binders
remain fixed contributions. Both sequences are duplicate-free. Capture rejoins
checked dependency contents to independent inference. Recovery validates scope
and exact canonical re-encoding, not compiler derivations. Version 3 callable
and version 2 baseline bytes reject rather than inventing a missing dependency.
The baseline version changes because child components share its envelope.
The calling, terminal-permission and representation components use version 8;
selected-provider uses version 10 and external-supply uses version 7.
Calling applications and service signatures retain a separate supplying
application lifetime count and the root trait's explicit lifetime argument
coordinates. Signature coordinates order the root declaration's binders, the
supplying conformance's binders, then the requirement's own binders. A region
used both as a trait lifetime argument and inside a supplied type retains the
same coordinate. Uninstantiated service declarations have no supplying binders
and retain the identity map for their trait lifetimes. Older components reject
rather than inventing the omitted scope. These signatures also retain exact
nominal case membership. Conformance and
physical-calling component schemas remain version 1. Nominal membership uses
contract-expression tag 22 with a recursive subject and exact nominal case;
it carries neither a constructed RHS value nor a selected operator meaning.
Existing expression tags retain their encoding. The shared expression vocabulary
versions the complete review, review rows, baseline, and every signature-bearing
policy component. Text grammar, normalized comparison-row framing, canonical-row
recovery, and ledger versions remain unchanged; their enclosing schema bindings
already reject unsupported policy/review meaning.
Unknown policy versions are refused; recovery does not guess missing meaning
from old signatures. Source pins, graph edges and project decisions belong to the
manager's lock envelope, not this policy record. Compiler proof/discharge and
row-source custody are not policy identity or substitutes for fresh admission
validation.

Domain establishment routes retain checked-requirement tag 0 and boundary-
requirement tag 1 with their existing trait and requirement nominal identities.
Exact-machine tag 2 carries one nominal identity: its package owner and complete
normalized callable declaration identity, including overload shape and attached
owner. Canonical route ordering includes the closed kind and its matching
identity payload. Public exact-machine routes survive review rows and complete
policy binary/text recovery. Private issuer catalogs retain the same identity
payload without publishing the issuer as ordinary consumer API. Their source
occurrences remain publicly exposed authorization metadata; ordinary package
ownership, dependency and declaration-access checks still apply.
Recovery validates inert structure and canonical encoding; a decoded issuer
identity is not authority to establish a qualification.
The added kind versions the review, review rows and complete policy baseline;
recovery-envelope and text-grammar framing remain unchanged.

Structural predicate paths retain field tag 0 and case tag 1 with their existing
string payloads, and fixed-index tag 2 with an exact little-endian `u64` payload.
Indexes are numeric coordinates, not names. The closed vocabulary increment
versions the enclosing review and signature-bearing policy schemas above;
old decoders reject tag 2 and old schema envelopes reject on current recovery.
Recovery bounds framing and preserves coordinates; it does not reconstruct an
array declaration or grant an executable projection from an inert review row.

The complete baseline also has text format version 1, introduced by the exact
header `omega_package_policy_text 1` followed by LF. It names the binary format
and baseline schema before the package-policy record. `field <name> { ... }`
and `record <name> { ... }` delimit named structure; static names use lowercase
ASCII letters, digits and underscores. `sequence <count> { item { ... } ... }`
retains count and order. `option none` and `option some { ... }` distinguish
absence from a supplied value. `tag <variant> <byte>` names each closed variant
without changing its binary tag. Numeric primitives use their explicit width
and canonical decimal spelling. A plain computational integer type uses primitive
type tag 13 with a signedness boolean and carries no width. Booleans use
`true` or `false`.

Strings and byte fields use quoted ASCII with `\"`, `\\`, and lowercase
`\xhh` escapes; non-ASCII UTF-8 bytes remain lossless. Fixed identity digests use
64 lowercase hexadecimal digits. Indentation is two spaces per markup scope,
every row ends in LF, and the complete named traversal determines field order.
Recovery reconstructs the same binary scalar stream, performs existing typed
recovery, then requires an exact streaming text rerender. Labels and container
boundaries are validated grammar, not ignorable comments over opaque bytes.
The text ceiling is 32 MiB, markup depth is 1,024, and the existing 4 MiB binary,
65,536 aggregate element, 128 semantic depth and 64 MiB owned-storage ceilings
remain. Reconstructed binary capacity is charged before typed recovery and its
canonical scratch; verification does not allocate another expanded text buffer.
It adds no proof, acceptance or replay fields and changes no binary schema.

Complete normalized audit rows have their own version 2, independent of
legacy review row version 96. Binary rows start with
`OMEGA-PACKAGE-POLICY-ROW` and a zero byte; named text starts with
`omega_package_policy_row_text 1` and LF. Each row binds its row and baseline
schemas, package, exact target, kind, initial/update decision classification,
audit classifications, and full policy value. The separate semantic key selects
the declaration or application being compared; it is not a report index.
Only explicit risk obligations need acceptance, initially and on update; an
ordinary public API row does not need approval just because it changed.

The closed kinds are header; the seven public declaration families; callable;
selected-provider association; terminal service and permission; representation
target, declaration, availability, selection and demand; external supply;
dangerous capability and slack; semantic dependency; and symbolic boundary
demand. The selected-provider association contains complete plans, families,
and closed D29 realizations together, preserving their internal canonical plan
links. Duplicate kind/key coordinates reject. No legacy row or whole-baseline
encoding is changed, and row text is not a whole-baseline recovery envelope.

One projection allows at most 65,536 rows, 128 MiB of requested row-table and
retained buffer storage, 1,048,576 sequence elements and recursive entries across
sizing and emission, and semantic depth 128. Each row allows 1 MiB of key,
4 MiB of canonical binary and 32 MiB of text. Callers may only lower them. The row table and key/binary/text output are measured and charged
before allocation; one budget can cover both compared graphs. Allocator
overhead and the already borrowed typed policy are not counted.

## Current capture support

[The V1 capture implementation](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/source-rust/subsystems/package-manager/review/evidence/v1-product-capture/capture.md) describes how capture tracks source and declaration
ownership and joins nominal structure. The table below says what is supported
now; it is not a history of schema versions. Supporting a declaration does not
mean its selected application, executable call or native realization is supported.

### Contract expressions and applications

| Form | Current identity and checks |
| --- | --- |
| Pure call / member path | One exact public-interface selection joined to checked owner environment. Retain receiver ordinal and qualified case/field chain, or optional receiver, exact entry target, and arguments. No global name fallback; helper bodies remain source-content identity. |
| Contract static argument | Exact selected callee telescope/category: concrete type, canonical const, caller binder ordinal, or exact machine entry. Recursive generic data applications retain checked base/telescope and caller lifetime ordinals; forwarded type/const binders rejoin caller categories. True nested machine applications and general mathematical arguments remain unsupported. |
| Generic binder | Zero-based ordinal into one static telescope: a trait's declared parameters, then the requirement's own; every other declaration starts at its own first parameter. A trait has no implicit subject binder, so capture and recovery number the same declared statics, and type identities spell the same ordinal as `type-parameter:N`. Recovery rejects an ordinal outside that telescope or in another category. |
| Byte literal | Typed decoded octets without an invented text encoding; escape-equivalent spelling is stable. |
| Array literal | Ordered recursive elements; an unsupported child rejects the complete row. |
| Record/case constructor | Exact qualified data, case, fields and recursive values, sorted by semantic field identity rather than source order. |
| Nominal case membership | Recursive subject and exact qualified case classifier, independently joined to the checked carrier and authored membership selection. It is not value equality, construction, or an operator overload; recovery retains identity without reconstructing foreign declarations or granting proof authority. |
| Index/range | Exact public-interface operator occurrence, builtin/declared meaning, collection, index/endpoints, and inclusive-end bit. |
| Cast | Structural operand, target, arithmetic policy, qualified domain/arguments, and value/recast form; no private domain exposure through a public contract. |
| `zero_value<T>()` | Exact qualified/alpha-normalized observed type, not layout bytes or a checker verdict. Quotients remain outside the representation-observer contract. |
| Collection length | Exact `length` selection on fixed array/slice after preferring an actual nominal field. Package fields keep their owner. |
| Unary `!` / `~` | Authored operator occurrence finalized to checked builtin meaning before projection. |
| Byte predicates / builtin functions | Exact closed predicate or fixed root builtin slot/kind. Same-spelled package/nested/generated declarations stay nominal; malformed receivers, static arguments, or symbol joins reject. |
| Named operator call | Exact operator resolution and authored occurrence; static namespace is not a value receiver. Target or reference-argument drift rejects. |
| Explicit mutable/write-only reference | Access mode plus recursively projected target and exact declared parameter type. Implicit shared lending uses receiving type and target, not a fabricated explicit node. |
| Atomic load | Recursive loaded value and closed ordering `NoOrdering`, `Receive`, or `GlobalOrder`; requires load form with no result carrier. Stores, RMW, swap, compare-exchange, invalid ordering, and carrier drift reject. |
| Float literal | Checked `f32`/`f64` format and exact IEEE bits, landed by typed operands or the owning result contract. No decimal display or unlanded literal. |
| Computed-receiver member | Receiver must fit the closed expression vocabulary; one finalized member selection rejoins the typed declaration and determines case identity. |
| Collection view | Shared slice, mutable slice, text view, or bytes: public call selection, retained intrinsic fact, and fresh owner/type-sensitive derivation must agree. Lookalikes stay nominal. |
| Named scalar const | Exact public static-argument selection, checked declaration/carrier, and canonical integer or Boolean value; Boolean requires the compiler-owned carrier. |
| Named structured const | Acyclic monomorphic checked record/pure sum recursively built from integers, Booleans, literal fixed arrays, and the same data cohort. Rerun syntax-free canonical validation against the declared carrier. Top-level arrays, generic/recursive carriers, private selection, and embedded-name spoofing reject. |
| Closed conformance argument | Exact owner, fact, call occurrence, static ordinal, and complete application. Reclose authored selection and compare declaration, ordered arguments, subject, and target-trait application. Type arguments, integer const literals, caller const binders, and selected supported public scalar/structured consts are retained. The target-trait telescope remains type-only in this lane; lifetime, machine, and general mathematical arguments remain unsupported. |

Missing, duplicate, redirected or stale selection custody is refused. These
forms keep already-checked public facts; they do not widen what calls the
checker accepts. Executable evidence projections and nested executable machine
applications are not admitted by adding a review row. Contract/bundle migration
must preserve exact occurrence, substitution, law/member, and witness joins.

Nominal membership capture uses Psi's exact carrier validator with the real
machine/state owner, declaration-owned subject, or exact parameter roster. Nested
static-machine signature guards support direct, borrowed, field and builtin-index
subjects without inventing an executable receiver. A same-spelled parameter from
another signature cannot supply that scope. A reserved `result` rejoins its exact
authored postcondition occurrence and owning machine's declared return carrier;
an equal carrier on another machine or a shadowing parameter is not that result.
Ordinary result field paths retain that root and exact declaration-owned field
coordinates, checked against both semantic dependency rows and member selections.
Domain predicates bind `self` through their declared carrier; data invariants
bind fields through their own nominal declaration. Both rejoin the exact authored
predicate occurrence and independently retained definition evidence, without an
invented executable owner. Projected subjects through indexes, case payloads or
unsubstituted generic carriers still need their own custody.
Legacy `proposition` declarations
remain subject to the [proof-contract migration](../../../../../wiki/spec/proofs/contracts.md#delivery-obligations);
their implementation fences are not requests to expand the retired surface.
Declared indexing requires its exact
application result, not an assumed collection element type.

Crash predicates are upper-bound guards, not proved requires/ensures facts.
Their projection checks the freshly rederived crash capsule, exact declaration
selections and recursive operands, without asking for proof-place dependency
rows, which the checked producer deliberately omits for guards.

Structural runtime-requirement scalars retain wrapping, saturating and trapping
conversions under distinct tags 11, 12 and 13, each carrying the target primitive
type and recursive operand. Tag 14 retains a representation view with that same
field order, without treating bit reinterpretation as numeric conversion. The
operand retains its source carrier. Neither capture nor recovery proves that a
trapping expression returns normally.

Tag 15 carries a collection's entry-parameter ordinal and structural path; its
length is live extent, not capacity (elements for element views, bytes for byte
views/fields). Tag 16 carries the entry ordinal, collection path, first recursive
index, ordered recursive inner indices, element path and primitive result type.
Each index retains its own bounds obligation; selectors are not flattened into
an offset. These forms use the same recursive scalar/Boolean grammar in full
review and callable policy. Compiler-local storage handles cannot be encoded as
entry parameters. Callable validation recursively checks scopes within all
selectors, including runtime indexes inside structural paths, and rejects private
locals and assignment-only indexes. Recovery keeps the existing shared depth,
element and allocation ceilings and remains inert; fresh checked-source
reconstruction is still required. This vocabulary versions review 138, rows 96,
callable policy 8 and complete baseline 9. Other policy components, text grammar,
normalized-row framing and ledger versions are unchanged.

The evidence can encode these forms; not every written requirement reaches
them yet. Psi 05's entry normalization of ordinary expression requirements
currently declines indexed reads, nonempty-path lengths, policy casts and
representation views. Whole-view entry lengths get through; membership-derived
requirements have a separate checked subject producer. `CRASH-CONTRACT` holds
the general entry-normalization work. Package capture does not invent an
omitted requirement tree.

Outcome-specific guarantees retain exact result-data/case identity and canonical
fact joined to their checked guarded owner. Ordering is not meaning, but moving
a fact to another case is. They cannot collapse to unconditional postconditions.
Each non-crash public-operator fact rejoins one exact operator owner row. Operator
crash tables must match fresh derivation, including crash-free entries; cause/guard
sorting and deduplication preserve identity, not changed guards.

Public consts retain declared carrier and supported canonical value even when
unused. Public operators retain exact overload coordinate, boundary status, fixed
spelling, signature, and declaration contracts independently of uses. Whole public
conformances retain declaration-owned visibility, normalized telescopes, subject,
trait application, and inherited checked requirements. Member bodies/states and
inline/reference/default choices do not enter public conformance identity; their
signatures and substituted laws still validate. A requirement-local satisfier and
its optional grouping alias do not become a whole-conformance declaration.
Explicit/inferred selections keep visibility and direct-dependency admission.

Public conformance target lifetimes use declaration-order ordinals into the
public conformance telescope, with arity/in-scope checks and substitution through
inherited requirements. Exact-requirement realization edges instead retain raw
machine ordinals privately for substitution and expose the first-occurrence
equality partition in target-trait order for legacy provider/review identity.
Repeated arguments are valid. Private renaming, reordering, or unused binders
must not change that partition. The complete policy signature retains actual
lifetime arguments as well as the partition; it must not reconstruct them from
the lossy legacy row.

### Operator realizations and D29 applications

Checked realizations rederive exact signature-directed selection and the
structural equality/`&&` contract judgment. Crash refinement groups by exact
cause and substitutes parameters: every provider route must belong to the
operator route set. An unconditional operator route admits any provider route
for that cause; an unconditional provider route needs an unconditional operator
route. Omitted causes narrow; added causes or stronger routes reject. This is
structural containment, not a general implication prover. Outcome-specific
operator contracts remain unsupported until their refinement rules exist.

Supported local fixed-token checked adapters cover binary arithmetic/comparison
and two-operand indexing, using the same exact overload coordinate as the named
surface. Range, unsupported arities, lifetime/static-machine applications,
bodyless/external generic realizations, and unsupported alias paths reject.
Checked type/const-generic declarations retain both complete positional
telescopes; categories and const carriers are exact, and provider type-property
bounds may weaken but not strengthen the requirement. Declaration evidence is
not coverage.

Actual applications have distinct role payloads:

- Monomorphic checked bodies bind the exact overload plus explicit empty
  application, strong selected-plan identity, realization machine/entry state,
  and freshly checked machine-contract commitment.
- Type/const checked-body applications retain ordered qualified type/canonical
  const arguments, selected plan, generic template, concrete machine/state,
  specialization commitment, and contract commitment. Psi derives applications
  from authored operands; ordinary-helper and provider specialization alternate
  to a local fixed point. The authored generic API remains intact.
- Monomorphic compiler intrinsics bind the checked use, strong plan, exact
  requirement, aligned provenance, and rederived closed execution identity.
  They do not fabricate a checked-machine contract.
- Producer-side symbolic demands bind the exact public callable, complete
  operator-overload coordinate, stable requirement identity, authored locations,
  and direct operator-type-binder to callable-type-binder mapping. Named
  type-only uses are the bounded producer. Private, nested symbolic, const,
  lifetime, machine, fixed-token, and statement forms are absent or unsupported.

Applications deduplicate only when fully equal, keeping every authored location. Missing/open/substituted applications, stale specialization,
and category/carrier drift reject. Foreign symbolic substitution, unsupported
Terminal continuations, and native physical coverage remain downstream work.
No role claims package acceptance, an audit, or the complete reachable set from
a provider assertion.

The closed intrinsic vocabulary includes builtin functions, ten primitive float
binary operations across both permanent formats, named-float negation, and
conversions retaining source/target/domain. Primitive float execution additionally
requires the exact fixed token. A generic external operator cannot be published
as an executable template when no catalog entry or application replay consumes
it.

### External executable supplies

Each external key is self-contained for callable shape: exact signature,
lifetime/static telescopes, parameter modes/types, result, and one tagged trait,
operator-overload, or top-level requirement application. Supported authored
aliases are separate key fields, not declaration renamings. Public and private,
selected and unselected leaves remain disclosed. Missing/duplicate supply,
malformed payload, detached table-field type, or requirement/plan drift rejects.

Top-level external requirements support ordinary type, const, static-machine,
and conformance-bound telescopes under fresh recursive refinement. Type-property
bounds may weaken but not strengthen; const carriers and positional uses remain
exact. Every provider conformance demand matches a distinct requirement demand,
preserving evidence-binder presence, subject ordinal, trait, selected application,
lifetimes, and structural arguments. Ignore only local evidence-binder numbering.
Both complete telescopes remain identity even when a demand is omitted.

Under the ratified Build-owned native-binding contract, evaluated imports require
a bijection between retained typed native-binding intent receipts and the complete
evaluated binding table, including private/runtime-unselected rows. Retain the
exact designated requirement/application, target, immutable supplier package,
calling policy, atomic locator, and authored selection/evaluation provenance;
neither a `via` span nor a synthetic forwarding callable is an identity anchor.

Native binding rows use application tag 0 for a monomorphic binding and tag 1
for a closed generic application. Each carries one checked plan. Baseline version
67 adds tag 2 for a generic import with no concrete application on the reviewed
target. The row carries the authored callable, its signature and named unbound
parameters, the selected policy (or the target default), the source occurrence
and the evaluated import receipt digest. Its calling-plan list is empty.
When a caller supplies concrete arguments, its checked application gets a
separate row for each distinct tuple. Older concrete rows keep their encoding.

The current materializer still captures typed `via` expressions and bodyless
declarations. That schema is legacy migration work under
`BUILD-OWNED-NATIVE-BINDINGS` in [the task board](../../../../../TASKS.md#priority-human-set-only),
not an alternate accepted binding API. Migration must change affected schema
identities rather than reinterpret those existing records. Legacy review
retains the exact target, atomic locator, producer package/callable/closure,
evaluator semantics and measured usage, evaluation result, materializer
schema/result, and locator/aggregate commitments. Every axis affects legacy
review bytes. The normalized policy component intentionally excludes these
execution receipts, as specified above. Atomic locators retain all four forms,
including Mach-O install-name plus dyld symbol.

Known Linux boundary intrinsic rows include distinct exit-process and write-byte
catalog identities. Exact package/toolchain source, declaration, signature,
conformance, plan, and target-origin joins precede physical realization. A
targetless inferred row cannot close physical execution. Unit result or a
provider-known nonreturning implementation does not establish semantic terminal
completion. That separate unresolved contract is owned by
[Terminal observations](../../../../../wiki/spec/terminal-psi/observations.md).
The bounded write-byte native path binds the exact scalar source and syscall
materialization span; constants and preceding internal Unit-call homes are
supported, while incoming parameters require their own replayable ABI ledger.
These are target-specific execution limits, not package-review authority.

### Selection, permission, and representation rows

Selected-provider rows retain exact published and checked realization reach.
Grants join one complete selected plan by strong identity and retain authored
build custody. Compact report fingerprints and selector strings are not admission
identity. Explicit operator families retain family/provider/target/authority,
complete declaration coverage, and exact coordinate-to-plan mapping; unrelated
individual choices do not imply a family.

A terminal-permission row retains exact service, complete schema identity,
requirement, and canonical permitted classes. Consumer-policy provenance does
not imply the declaring package granted itself permission. It records a grant,
not an exercised or admitted terminal mechanism. Transitional broad summaries
grant nothing.

Representation records keep these cases separate:

- Unbound package-owned opaque declaration.
- Public producer availability: opaque, named conformance to the exact compiler
  interface, and checked public carrier; no consumer choice or ABI claim.
- Selected inert semantic-copy application: freshly harvested authoritative
  selection, structurally copyable carrier graph, complete conformance and
  strong selection commitments; no native-copy or actual-use claim.
- Actual by-value consumer demand: target-closed requirement application,
  complete shape graph, exact opaque occurrences/paths, replay-validated
  placement, calling policy, and strong selection/boundary-plan identities.

The selecting package owns its selections/demands even for foreign opaques.
Unused/reference-only choices do not create by-value demand. Capture records
shape roots during materialization rather than guessing from equal layouts.
Representation changes recommend audit; they do not assert native verification.
See the [representation contract](../../../../../wiki/spec/build/opaque_representations.md).

### Non-executable quotient rows

The non-executable quotient entrance reruns the transactional extractor, checks
exact batch equality, and selects a nonempty requested-package subset of public
total faithful `define` or transport-backed `lift`. Rows retain complete
callable/application identities, positional relations, theorem
roles/applications/contract positions, eligibility, the representative-ordered
runtime argument map, and the complete result flow: the result-statement
coordinate, immutable-alias depth, and — for a finite forwarding machine — the
state count, result-state position, and forwarding edges. Source custody is the
authored public operation, not synthesized typed calls. Congruence-only lift,
closed literal arguments, generic/private/unselected/wrong-package or drifted
batches remain unsupported, as do ordinary executable quotient requests. This
limited row does not mean the mathematical-proof migration is done.
