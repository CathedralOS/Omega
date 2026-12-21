# Authority values and qualification evidence

Library-issued authority follows the domain and provenance rules below. Static
[provider slots](../build/component_publication.md#provider-slots-and-era-entry)
select implementations, not authority values. Calling a boundary requirement
still requires its declared domains, resource provenance, reach, and receiver
policy; provider selection neither discharges those obligations nor creates
data that can carry them.

Library-defined runtime authority combines ordinary data with checked
qualification and provenance. Fields carry runtime values, while domain
membership states an established authority, validation, interpretation, or
historical fact under its declared theory. Rebuilding equal fields does not
recreate routed provenance, and qualification adds no runtime tag.

Multiplicity belongs to the carrier. Code must consume or transfer an owned
linear resource; casting away its visible qualification never discharges the
claim. A fabricated or dequalified backing descriptor has no legal resource
consumer.
Representation, minting, qualification, content, permissions, and root lineage
are independent: a layout specifies how bits move, not who may create or
discard authority. See [opaque representations](../build/opaque_representations.md).

A conserved resource fact needs a non-copyable carrier. A must-discharge
obligation needs a linear carrier or a separate linear token, whereas a
reusable historical fact can qualify a copyable carrier. Non-copyability does
not imply divisibility. [Domains](../language/domains.md) own qualification,
explicit casts, aliases, and domain composition.

## Domain access authority

A [domain-owned access policy](../language/domains.md#domain-owned-read-and-write-authority)
holds separate establishment, reader, writer, and consumer lists, plus an
optional automatic cleanup target. Establishment controls who may introduce
provenance (or construct fresh values on a `data` declaration's default
domain), not later accesses. Consumer routes control who may dismantle the
governed carrier or retire the domain via `-Domain`. Access routes permit
specific operations on specific qualified subjects without adding backing,
loans, validity, resource supply, or concurrency guarantees. Neither the domain
owner nor the carrier owner gets ambient access.

Exact route resolution and the private-route metadata exception below apply to
all four authorization lists and the automatic cleanup target. Their
authorities stay separate: an issuer is not implicitly a reader, writer, or
consumer, and an access or consumer route is not an issuer. Requirement routes
intentionally admit selected conformers, with boundary admission where needed.
Authorized readers and writers may delegate scoped read/write access to checked
helpers, without letting that grant escape its authorizing scope; establishment
and consumption are exact-declaration authorities and never delegate to
unlisted helpers. Transport or `as` casts cannot turn a restricted view into
unrestricted read/write authority or bypass consumer and cleanup obligations.

## Initial-call authority

Permission to start an activation, alter an interrupt mask, or invoke any other
dangerous control operation must exist before the call. A task claim or mask
guard returned afterward cannot authorize the call retroactively.

Protected issuance specifies which operation may establish a qualification, not
which callers may invoke that operation. A public zero-input issuer still
exposes a dangerous action to every caller unless its entry contract is gated.
Task startup requires explicit runtime-authority data or a borrow, and mask
saving requires explicit controller-authority data or a borrow; their checked
qualifications and provenance bind the specific instance and execution context.
Restricted establishment and applicable access/call obligations must guard those
inputs—an unrestricted domain name or a linear carrier alone grants no
permission.

Build library authority using an existing domain `AccessPlan`, exact
`Issuance::Only` routes, and ordinary checked preconditions. An admitted entry
establishes initial authority under its contract, and checked code passes it
downward. Reuse the runtime or controller handle instead of inventing endless
token chains. Permission to start is checked separately from having sufficient
storage, reservations, backing, lifetime, and custody for the execution.

Provider selection picks implementing code. Boundary and foreign admission
justify external behavior, incoming resources, and assumptions, while qualified
arguments prove the caller's authority over the specific subject. `reaches`
records possible effects and grants none of these, and forming a
[native borrow](native_borrows.md) grants no domain membership.

Enforce the same obligation at the lowest callable dangerous primitive, or make
it unreachable outside a checked restricted route: wrapping an unrestricted
primitive leaves the hole open. Scoped delegation must preserve the exact
subject and authority; default provider status, core visibility, and
implementation names never bypass it. The checker rejects unauthorized direct
calls, fabricated qualifications, and claims rebuilt from equal fields.

## Completion authority and implementation selection

For library-defined completion obligations, merely holding an unqualified value
grants no authority; a protected domain's checked establishment and retained
provenance supply the authority its contract states. Forwarding the qualified
value preserves that evidence under ordinary ownership and domain rules, so the
recipient need not be the issuer. A domain name, equal fields, or unchecked
reconstruction cannot replace it.

Completion checks the operation's declared domain preconditions along with any
issuer, installation, or occurrence relationship its contract requires, and
linear obligations still obey consumption and transfer rules. Running outside
the issuing entry neither discards retained domain evidence nor calls for a new
kind of completion authority.

Implementation selection is separate. Calling a public boundary-trait
requirement still needs a selected, admitted implementation under ordinary
provider rules. The qualified argument supplies authority; it does not pick a
machine body.

## Establishment routes

`boundary machine` governs crossing control, calling, reach, and guarantees;
`boundary trait` declares service requirements and provider relationships;
`boundary data` defers representation to a crossing. Direction comes from
supply and use, not the keyword, and none replaces claim evidence.

A domain's `requires` clauses state predicate obligations, and its `access`
policy states [`Issuance::Only`](access.md#plans-and-admitted-supply) with
exact `|reflect|::callable` descriptors for the trait requirements or machines
allowed to establish provenance. A domain with no policy, or with
`Issuance::Unrestricted`, allows qualification whenever its predicates and
carrier rules hold—even on a linear carrier; omission is not a private or empty
issuer list. Every protected library claim must declare its authorized routes,
since neither linearity nor a domain name implies protection. An explicit empty
establishment list allows no fresh issuer and is not equivalent to omission.
Existing evidence can still be forwarded without turning the forwarding machine
into an issuer.

Each descriptor names an alternative origin, not a call. The reflected path
must resolve to one exact declaration without consulting an expected result or
picking among satisfiers; ambiguity across overloads or declaration kinds
rejects. Adding an overload can break establishment selectors, and
compatibility reports attribute that break to the selected declaration.
`as Name` labels a satisfier edge or picks a complete conformance where allowed
by grammar, never an overload.

### Requirement and exact-machine routes

Each route records a closed target kind and exact declaration identity:

| Target | Authorized origin |
| --- | --- |
| Trait requirement | An exact invocation through that requirement and a valid selected conformance. This includes a call by name to a machine that declares that edge, and a call through a selection explicitly bound to it. |
| Plain machine declaration | That exact machine's direct invocation. |

A public ordinary requirement deliberately admits valid downstream checked
conformers, while a public boundary-trait requirement also requires provider
selection and admission. An exact-machine route may name any free or attached
machine that declares no requirement edge; visibility controls who can select
it. Because a [declared conformer](../language/conformances.md#binding-a-machine-to-a-requirement)
runs only through its requirement, policies must name that requirement—naming
the conformer as an exact-machine route rejects. No machine holds two route
authorities, and naming a machine neither seals a trait nor grants authority to
other machines in its package.

Authorization covers only the named requirement, not other members of its
trait. A private requirement may allow multiple implementations without letting
consumers supply their own. Visibility limits who can select or implement an
issuer, not who can receive or forward its result.

Compiler-owned classifications may restrict eligible route kinds further, such
as requiring admitted boundary routes for opaque progress profiles; general
machine-route support does not relax those classification contracts.

At an authorized checked result boundary, the compiler introduces declared
provenance only for the exact result subject after independently verifying
carrier validity, predicates, and result/custody obligations. The body cannot
assume the qualification it is introducing to prove those obligations or its
own call preconditions. Route authorization supplies provenance, not an axiom
for arbitrary predicates, and a result annotation alone is never enough.
Forwarding existing evidence works instead; a public wrapper returning an
issued value does not become a new issuer.

A boundary-trait requirement may spell authorized issuance in four ways:

- an `ensures` clause on the bare result;
- the requirement's declared result type carrying `Value in Domain` (where the signature
  constraint itself is the issuance witness);
- a selected case payload of the owned result carrier whose declared type
  carries the domain on the domain's own target carrier; or
- an `[erased]` field of the owned result carrier (or of a selected case payload
  or installed entry carrier) whose declared type is the domain's target
  carrier carrying the domain (including value-indexed erased carriers such as
  `Region<AddressSpace, ReadWrite, ZeroFilled, base, length> in Backed & Vacant`
  indexed by sibling executable fields of the same carrier).

In each form, the policy descriptor names the exact called requirement. A
case-payload or `[erased]`-field grant carries the same authority as a
bare-result grant within that carrier or case, whereas putting the constraint
on an unrelated carrier mints nothing. A call that consumes a live owned claim
of the same family transfers it rather than minting fresh supply.

An exact-machine route does not bypass a boundary declaration's supply,
provider, or admission rules. A plain machine gains no requirement authority
from a selection row or binding expression attached to it: the checker verifies
its body without that authority, so a body relying on it rejects at its own
declaration. A separately authorized exact checked machine establishes its own
declared result provenance. A checked conformer issues through a written cast
in its body; binding attaches no domain to a result.

### Private issuer routes

A public domain may name a private trait requirement or private concrete
machine that its author can select. This records issuer authorization without
exposing that route as public API: a private trait blocks external conformance,
and a private machine blocks external selection, while public wrappers can
still return established values.

Interface and proof evidence keep the exact route kind, owner, declaration,
subject/signature correspondence, and semantic dependencies so verifiers can
still match establishment sites against authorized routes. Private does not
mean secret and never permits stripping evidence or hiding admissions.
Consumers cannot name, call, conform to, or select private declarations through
that metadata. Public carriers, predicates, signatures, and ordinary
declaration selections keep their usual visibility rules.

The domain declaration owns its route catalog. Downstream code cannot add
routes or substitute a same-spelled issuer. Changing the authorized route set
changes the domain's semantic interface; replacing a checked body keeps the
same route but still requires verifying its exact contract. No new sealed-trait
feature or runtime issuer registry is needed.

### Membership and boundary evidence

Predicate-only membership follows from checked predicates, including guarantees
of checked validation or admitted evidence. A routed domain also requires an
authorized establishment, existing fact, propagation, checked transformation,
or admitted boundary occurrence; proving its predicates alone creates no
provenance. When a domain has both predicates and routes, its predicates must
hold at the established subject.

Domain predicates follow declaration visibility: consumers can prove public
predicates, while private predicates are exposed through checked validators and
guarantees. Neither package ownership nor a qualified result annotation confers
ambient issuance authority. Every checked implementation must justify its
guarantee through proof, existing evidence, validation, transfer, or an exact
authorized establishment site.

For an admitted membership guarantee, the boundary-trait requirement supplies
the contract and the domain authorizes that requirement; an assertion on an
unrelated accepted boundary machine is not enough. The subject must be bare
`result`, a selected case payload or `[erased]` field of the owned result
carrier as above, or an ordinary parameter (or `[erased]` field of an installed
entry carrier parameter) of the domain's carrier. A routed result binds the
selected occurrence, whereas parameter introduction requires an installed
external-root call (at an ordinary call, that parameter is a precondition). Only
an authorized establishment route can issue the qualification. The receipt
records the boundary trait, exact requirement and signature, subject position,
selected provider, and installation/invocation evidence.

A checked adapter implementing a boundary-trait requirement does not gain the
same admitted authority on direct calls. Semantic checking consumes the
requirement and receipt before dispatch selects the adapter; a look-alike
requirement, ordinary call, or source entry marker cannot substitute for that
crossing.

The compiler never inserts validation reads just because they could verify an
arrival premise, because doing so alters work, reach, and device effects. A
checked runtime validator that can reject must publish an ordinary outcome or
explicit crash contract. Violating an admitted provider assertion is a trust
violation, not a compiler-invented recoverable error.

## External roots and issuance

Fresh content comes from only two places: selected admitted provider issuance
with exact supply and custody evidence, or a statically enumerable installed
parameter position with verifier-reconstructed finite capacity. In both cases,
the domain must authorize the requirement. This holds for every content-bearing
domain, whether or not it declares an access policy or backing storage: there is
no proof-only content minting route. Checked transformations operate on existing
accounts; constructors, `as +Domain` casts, result annotations, implementing a
requirement, and ordinary calls cannot mint new capacity.

Provider-backed introduction separates three obligations:

| Obligation | Evidence |
| --- | --- |
| Per-invocation geometry | Ordinary normalized postcondition over parameters, callable-entry places, and result paths. |
| Fresh issuance | Admitted separation from other live exclusive issuance over backing in the issuer's custody; shared aliases are explicit. |
| Cross-provider custody | Stable backing identity and common custody root for providers sharing that backing. |

The provider plan and invocation keep the geometry theorem, backing, issuer,
live-issuance premise, lineage, alias class, and trust provenance. One n-ary
separated relation bounds multiple newly established results together, and
transferred input content is never counted again as new supply. No
source-visible backing-receipt binder is required. A result-selected base may
prove size, never freshness. A provider-neutral grant handoff is an optional
transformation, not another prerequisite or minting route.

External correspondence is a scoped hypothesis, not a proof about firmware,
hardware, or an OS. Only an owner-authorized selected invocation may import it,
and derived obligations cannot be admitted by disguising them as root claims.
Verification rechecks downstream consequences and retains the premise for
receiving-policy acceptance. Checked splits of already-owned storage need no
new admitted seam, and checked combinations of existing claims need no fresh
issuance just because they take multiple inputs—they prove output authority
under [general resource rules](measure.md#library-resources-and-language-mechanisms).
[Conserved measures](measure.md) own conservation, while
[core memory](memory.md) defines backing geometry, residency, and mapping
contracts over those mechanisms rather than compiler-owned container or
allocator policy.

## Evidence identity and reports

Facts record whether they were checked, transferred, validated, or accepted.
Accepted origins name the domain, subject, requirement, selected provider, and
receipt. Checked route introductions also record target kind and identity
(requirement or machine), established result subject, and invocation evidence.
Private route references stay verifiable without letting downstream code select
them by name. Authority-flow reports attribute acceptance, derivation,
retention, return, release, and acquisition to packages, while content reports
also record projection, backing, lineage, outcome mapping, and conservation
evidence. Private checker witnesses are never public domain or type identity.

Compact hashes serve only as report, cache, and compatibility coordinates—never
as artifact, installation, replay, or admission authority. Acceptance keeps
canonical bytes, exact structural subjects, or domain-separated
collision-resistant commitments to them; hashing a summary built from compact
coordinates does not authenticate the underlying subjects. Authored schema
numbers, compiler graph coordinates, and runtime lifecycle tokens get their
uniqueness from their issuing namespace and replay rules; they are not hashes.

1. **Compact fingerprints (`u64`):** Report, display, and compatibility
   coordinates only. They never establish identity, admission, or authority.
2. **Structural and content commitments (256-bit BLAKE3):** Omega-owned
   content, package-key, request-subject, calling-plan, physical-contract,
   lockfile, and internal compiler commitments use domain-separated 256-bit
   BLAKE3. Stages passing the same immutable object may use its existing
   identity directly. Exact structural comparison also suffices when both
   values are available and the contract needs only equality. Collision
   resistance matters when an untrusted dependency supplies bytes the compiler
   compares against another package's commitment.
3. **External file formats:** Use the hashes their platforms require (such as
   SHA-256 for macOS Mach-O `LC_CODE_SIGNATURE` and Git object IDs under
   [resolver security](../packages/resolver_security.md)).

Static `accepts` and `returns` rows describe qualification and authority flow,
not a runtime fact. Establishment still requires the exact invocation, semantic
subject, ABI placement, and authorized receipt. Representation-only demand is
reported even without service reach or accepted qualification, and opacity
alone admits no proposition. [Provider selection](../build/provider_selection.md)
and [interrupt obligations](../build/interrupt_obligations.md) define their
installation joins.
