# Authority values and qualification evidence

Library-issued authority uses the domain and provenance rules below.
Static [provider slots](../build/component_publication.md#provider-slots-and-era-entry)
select implementations but are not authority values. Calling a boundary
requirement still owes its declared domains, resource provenance, reach, and
receiver policy; provider selection neither grants those obligations nor creates
source data that can carry them.

Library-defined runtime authority uses ordinary data plus checked qualification
and provenance. Fields carry runtime information; domain membership states an
established authority, validation, interpretation, or historical fact according
to its declared theory. Reconstructing equal fields does not reconstruct routed
provenance. Qualification adds no runtime tag.

Multiplicity belongs to the carrier. An owned linear resource must be consumed
or transferred; casting away its visible qualification cannot discharge the
claim. A fabricated or dequalified `Extent` has no legal resource consumer.
Representation, minting, qualification, content, permissions and root
lineage are independent: a layout says how bits move, not who may establish or
discard authority. See [opaque representations](../build/opaque_representations.md).

A conserved resource fact requires a non-copyable carrier. A must-discharge
obligation requires a linear carrier or an independent linear token; a reusable
historical fact may instead qualify a reusable carrier. Non-copyability does not
itself imply divisibility. [Domains](../language/domains.md) owns qualification,
explicit casts, aliases, and domain composition.

## Domain access authority

[Domain-owned access policy](../language/domains.md#domain-owned-read-and-write-authority)
contains independent establishment, reader and writer lists. Establishment controls
introduction of provenance, not all later accesses. Access routes authorize
specific operations on specific qualified subjects; they add no backing, loan,
validity, resource supply, or concurrency guarantee. The domain owner and carrier
owner gain no ambient access privilege.

Exact route resolution and the private-route metadata exception below apply to
all three catalogs. Their authority is distinct: an issuer is not implicitly a
reader/writer, and an access route is not an issuer. Requirement access routes
deliberately admit selected conformers, with boundary admission where applicable.
Authorized invocations may delegate scoped access through checked helper calls;
the grant cannot escape its authorizing scope. Ordinary transport or `as` cannot
launder a restricted view into unrestricted read/write authority.

## Initial-call authority

Under `sealed-runtime-providers` (settled 2026-11-12), permission to start
an activation, change an interrupt mask or invoke another dangerous control
operation must exist before the call. A legitimate task claim or mask guard
returned afterward cannot authorize the action retroactively.

Protected issuance answers which operation may establish a qualification; it
does not authorize every caller to invoke that operation. A public zero-input
issuer can still expose a dangerous action to every caller unless its entry
contract is gated. Task startup takes explicit runtime-authority data or a
borrow, and mask saving takes explicit controller-authority data or a borrow.
Their checked qualifications and provenance bind the particular instance and
execution context. Restricted establishment and applicable access/call
obligations must protect those inputs; an unrestricted domain's name or a
linear carrier alone supplies no permission.

Use the existing domain `AccessPlan`, exact `Issuance::Only` routes and ordinary
checked preconditions for library authority. An admitted entry may establish
initial authority under its contract and checked code may pass it onward.
Reuse the appropriate runtime/controller handle; this introduces no endless
chain of token types. Permission to start is separately checked from storage,
reservation, backing, lifetime and custody sufficient for that execution.

Provider selection chooses the implementing code. Ordinary boundary/foreign
admission justifies exact external behavior, incoming resources and assumptions;
qualified arguments establish the caller's authority over the particular
subject. `reaches` records possible effects and grants none of these. Forming a [native borrow](native_borrows.md) grants no domain membership.

Enforce the corresponding obligation at the lowest callable dangerous
primitive too, or make it inaccessible except through a genuinely checked
restricted route. A guarded wrapper around an unrestricted primitive does not
close the hole. Scoped delegation must preserve the same subject and authority;
default provider status, core visibility and an implementation name do not
bypass it. Reject unauthorized direct calls, fabricated qualification and
claims reconstructed from equal fields under the existing provenance rules.

## Completion authority and implementation selection

The settled decision `boundary-requirement-call-without-installation` uses
ordinary domain discipline. For library-defined completion obligations, bare
possession of a value grants no authority. A protected domain's checked
establishment and retained provenance provide the authority its contract states.
Forwarding the qualified value preserves that established evidence under the
ordinary ownership and domain rules; the recipient need not be its issuer.
A domain name, equal fields, or an unchecked reconstruction cannot replace it.

Completion checks the operation's declared domain preconditions and any exact
issuer, installation, or occurrence relationship required by its contract.
Linear obligations remain subject to consumption and transfer rules. Being
outside the issuing entry does not itself discard retained domain evidence or
require a new kind of completion authority.

Implementation selection remains separate. A public boundary-trait requirement
still needs a selected, admitted implementation under the existing provider rules.
The qualified argument supplies the operation's required authority; it does not
automatically select a machine body. A missing-provider diagnostic calls for
repairing source selection or compiler propagation of an existing selection,
while preserving domain and provenance checks. It is not evidence that authority
transfer needs another owner decision.

## Establishment routes

`boundary machine` describes crossing control, calling, reach, and guarantees;
`boundary trait` declares service requirements/provider relationships;
`boundary data` leaves representation supplied at a crossing. Direction comes
from supply and use, not the keyword. None is a substitute for claim evidence.

A domain's `requires` clauses state predicate obligations; its `access` policy
states [`Issuance::Only`](access.md#plans-and-admitted-supply) with exact
`|reflect|::callable` descriptors of trait requirements or machine declarations
authorized to establish provenance.
A domain with no policy, or `Issuance::Unrestricted`, permits qualification wherever
the predicates and ordinary carrier obligations hold, including on a linear
carrier. It is not a private or empty issuer catalog. A protected library claim
must declare its authorized routes; neither linearity nor a domain's name gives
it implicit protection. An explicit empty establishment list authorizes no fresh
issuer; it is not equivalent to omission. Existing evidence can be transferred without making
the transferring machine a new issuer.

Each descriptor is an alternative origin, not a call. The reflected path must
resolve to one exact declaration without consulting an
expected result or selecting among satisfiers. Ambiguity across overloads or
declaration kinds rejects. Adding an overload can break establishment selectors;
compatibility reporting attributes that change to the selected declaration.
`as Name` labels a satisfier edge or selects a complete conformance where its
grammar allows it, never an overload.

### Requirement and exact-machine routes

The route retains a closed target kind and exact declaration identity:

| Target | Authorized origin |
| --- | --- |
| Trait requirement | An exact invocation through that requirement and a valid selected conformance. This includes a call by name to a machine that declares that edge, and a call through a selection explicitly bound to it. |
| Plain machine declaration | That exact machine's direct invocation. |

A public ordinary requirement deliberately permits valid downstream checked
conformers. A public boundary-trait requirement additionally requires provider
selection and admission. An exact-machine route may name a free or attached
machine that declares no requirement edge; its visibility controls who can
select it. A [declared conformer](../language/conformances.md#binding-a-machine-to-a-requirement)
invokes only through its requirement, so a policy names that requirement and
naming the conformer as an exact-machine route rejects. No machine holds two
route authorities. Naming a machine is neither
trait sealing nor an implicit grant to other machines in its package.

The authorization is for the named requirement, not every member of its trait.
A private requirement may have multiple permitted implementations without
letting consumers independently supply one. Visibility restricts who can select
or implement an issuer, not who can receive or forward its established result.

Compiler-owned classifications can further restrict eligible route kinds, such
as admitted boundary routes for opaque progress profiles. General machine-route
support does not relax those classification-specific contracts.

At an authorized checked result boundary, the compiler introduces the declared
provenance only for the exact result subject, after independently establishing
carrier validity, predicates, and ordinary result/custody obligations. The body
cannot assume the qualification being introduced to prove those obligations or
its own call preconditions. Route authorization is provenance evidence, not an
axiom proving arbitrary predicates. A result annotation alone remains insufficient.
Existing evidence may instead be forwarded; a public wrapper returning an issued
value does not become a new issuer.

The authorized issuance spellings on a boundary-trait requirement are an `ensures`
clause on the bare result, the requirement's own declared result type carrying
`T in D` (the signature's declared constraint is itself the issuance witness),
and a selected case payload of the owned result carrier whose declared type
carries the domain on the domain's own target carrier. The policy's establishment
descriptor names the exact called requirement in each; a case-payload grant carries
the same authority as the bare-result spelling, scoped to the selected case —
a payload wearing the constraint on an unrelated carrier mints nothing. A call
that consumed a live owned claim of the same family transfers it rather than
minting fresh supply.

An exact-machine route does not bypass a boundary declaration's ordinary supply,
provider, or admission obligations. A plain machine gains no requirement
authority from a selection row or binding expression that attaches a route to
it: its body was checked without that authority, and a machine that relies on
it rejects at its own declaration. A separately authorized exact checked machine
can establish its own declared result provenance. A checked conformer issues
with a written cast in a declared conformer's body; binding attaches no domain
to a result.

### Private issuer routes

A public domain may name a private trait requirement or private concrete machine
that its author is authorized to select. This is an issuer-authorization reference,
not publication of that route as consumer-nameable API. A private trait restricts
outside conformance; a private machine restricts outside selection. Public wrappers
may return established values without exposing either route for direct use.

The interface and proof evidence retain the exact route kind, owner, declaration,
subject/signature correspondence, and required semantic dependencies. A verifier
must still check that an establishment occurrence matches the authorized route.
Private does not mean secret, nor permit deleting evidence or hiding admissions.
Consumers gain no permission to name, call, conform to, or select private types
through that metadata. Public carriers, predicates, signatures, and ordinary
declaration selections keep their existing visibility requirements.

The catalog is owned by the domain declaration. Downstream code cannot append
routes or substitute a same-spelled issuer. A change to the authorized route set
changes the domain's semantic interface; replacing a checked body does not select
a different route, but still requires validation of its exact contract. No new
sealed-trait construct or runtime issuer registry is required.

### Membership and boundary evidence

Predicate-only membership follows from checked predicates, including exact
guarantees of checked validation or appropriately admitted evidence. A routed
domain additionally requires an authorized establishment, existing fact,
propagation, checked transformation, or admitted boundary occurrence. Proof of
its predicates alone cannot create provenance. If a domain has both predicates
and routes, its predicates must hold at the exact established subject.

Domain predicates obey declaration visibility. Public predicates may be proved
by consumers; inaccessible predicates are exposed through checked validators
and guarantees. Neither package ownership nor a qualified result annotation
provides ambient establishment authority. A checked implementation must justify
its guarantee from proof, existing evidence, validation, transfer, or an exact
authorized establishment occurrence as described above.

For an admitted membership guarantee, the boundary-trait requirement supplies the
contract and the domain authorizes that requirement. An unrelated accepted
boundary machine's assertion is insufficient. The subject is bare `result`,
a selected case payload of the owned result carrier under the spelling above,
or an exact ordinary parameter with the domain's carrier. A routed result binds
the selected occurrence; a parameter introduction requires an installed
external-root invocation. At an ordinary call that parameter remains a
precondition. Only an authorized establishment route can issue the qualification.
The receipt retains
boundary trait, exact requirement/signature,
subject position, selected provider, and installation/invocation evidence.

A checked adapter realizing a boundary-trait requirement does not acquire the same
admitted authority on ordinary direct calls. Semantic checking consumes the
requirement and receipt before execution dispatch selects the adapter. A
look-alike requirement, ordinary invocation, or source-authored entry marker
cannot substitute for that crossing.

The compiler does not insert validation reads merely because they could check
an arrival premise: that changes work, reach, and device effects. A checked
runtime validator that can reject must publish an ordinary outcome or explicit
crash contract. Violating an admitted provider assertion is a trust violation,
not a compiler-invented recoverable result.

## External roots and issuance

Fresh content has only two origins: selected admitted provider issuance with
exact supply/custody evidence, or a statically enumerable installed parameter
position with verifier-reconstructed finite capacity. The domain authorizes
the requirement in both cases. Ordinary checked transformations use existing
accounts; constructors, result annotations, implementing a requirement, and
calling it ordinarily cannot mint new capacity.

Provider-backed introduction separates three obligations:

| Obligation | Evidence |
| --- | --- |
| Per-invocation geometry | Ordinary normalized postcondition over parameters, callable-entry places, and result paths. |
| Fresh issuance | Admitted separation from other live exclusive issuance over backing in the issuer's custody; shared aliases are explicit. |
| Cross-provider custody | Stable backing identity and common custody root for providers sharing that backing. |

The provider plan and invocation retain the geometry theorem, backing, issuer,
live-issuance premise, lineage, alias class, and trust provenance. Multiple newly
established results are bounded together by one n-ary separated relation;
transferred input content is not counted again as new supply. No source-visible
backing-receipt binder is needed. A result-selected base may prove size, not
freshness. A provider-neutral grant handoff is an optional resource
transformation, not another prerequisite or minting route.

External correspondence is a scoped hypothesis, not a proof about firmware,
hardware, or an OS. Only an owner-authorized selected invocation may import it;
derived obligations cannot be admitted by disguising them as root claims.
Verification rechecks downstream consequences and retains the premise for
receiving-policy acceptance. Checked partitions of already-owned storage need
no new admitted seam. Checked combination of existing claims likewise needs no
fresh issuance solely because it has several inputs; it must prove the output
authority under the [general resource rules](content_custody.md#library-resources-and-language-mechanisms).
[Content custody](content_custody.md) owns conservation; [extents](extents.md)
describes library range contracts over those mechanisms, not compiler-owned
split/merge policy.

## Evidence identity and reports

Facts retain checked, transferred, validated, or accepted origins. Accepted
origins name domain, subject, requirement, selected provider, and receipt.
Checked route introductions also retain the exact requirement or machine target
kind and identity, established result subject, and invocation evidence. Private
route references remain verifiable without granting downstream name selection.
Authority-flow reports attribute acceptance, derivation, retention, return,
release, and acquisition to packages. Content reports additionally retain
projection, backing, lineage, outcome mapping, and conservation evidence.
Private checker witnesses are not public domain/type identity.

Compact hashes are report/cache/compatibility coordinates, never artifact,
installation, replay, or admission authority. Acceptance retains canonical
bytes/exact structural subjects or domain-separated collision-resistant
commitments to them. Strongly hashing a summary containing compact coordinates
does not authenticate the underlying subjects. Exact authored schema numbers,
compiler graph coordinates, and runtime lifecycle tokens instead derive their
uniqueness from their issuing namespace and replay rules; they are not hashes.

Named decision: `blake3-structural-commitments`, ratified 2026-12-03. Omega
separates hashes into three tiers so internal structural commitments are never
conflated with compliance-driven cryptographic signature suites:

1. **Compact fingerprints (`u64`):** Report, display, and compatibility
   coordinates only. They never establish identity, admission, or authority.
2. **Structural and content commitments (256-bit BLAKE3):** Omega-owned
   content, package-key, request-subject, calling-plan, physical-contract,
   lockfile, and internal compiler commitments use domain-separated 256-bit
   BLAKE3. BLAKE3 defeats adversarial input collisions (such as an untrusted
   dependency trying to match another machine's or package's commitment to
   misreport reach) without tying internal commitments to a cryptographic
   signature suite.
3. **Cryptographic signatures and platform-mandated hashes:** Artifact and boot
   signatures use algorithm-tagged, variable-length, hybrid-capable envelopes
   ([admitted executable installation](../build/executable_installation.md#artifact-admission-and-boot)),
   where post-quantum and compliance suites such as CNSA 2.0 belong. External
   formats keep the hashes their platforms require (such as SHA-256 for macOS
   Mach-O `LC_CODE_SIGNATURE` and Git object IDs under
   [resolver security](../packages/resolver_security.md)).

Static selected `accepts`/`returns` rows describe qualification and authority flow, not a
runtime fact. Establishment still requires the exact invocation, semantic
subject, ABI placement, and authorized receipt. Representation-only demand
remains reported even without service reach or accepted qualification; opacity
alone admits no proposition. [Provider selection](../build/provider_selection.md)
and [interrupt obligations](../build/interrupt_obligations.md) define their
installation joins.
