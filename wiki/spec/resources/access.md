# Access policies, views, and resident custody

[Conserved measures](measure.md) define claim-local roles.
[Boundary realization](../terminal-psi/boundary_calls.md) defines demanded
applications and selected provider evidence.

## Plans and admitted supply

`LayoutPlan` specifies representation and physical geometry with no access
rights. `AccessPlan` specifies a domain's (or data declaration's default
domain's) complete lifecycle and access policy: establishment authorization,
whole-subject and field read/write restrictions, whole-subject consumer and
retirement authorization, optional automatic scope-exit cleanup selection,
observation and operation demands, exposure, and required static boundary
reach, with no layout. Semantic fields belong to the type's schema; layouts
represent them. Establishment joins the normalized access plan, an
independently selected validated layout, and actual backing evidence.
`FieldEntry.representation: FieldPlan` is layout geometry, not permission.

```omega
domain Controller::Controlled
    requires self.configuration <= 100
    access ControllerAccess;
```

The `access` clause attaches one ordinary `AccessPolicy` implementation to a
named `domain` or to a `data` declaration's default domain. Predicates stay
propositions—including relationships across multiple fields—and policy
authorization cannot prove them. Multiplicity and semantic domain
contributions keep their usual judgments.

An ordinary named `AccessPolicy` implementation provides
`plan(subject: |reflect|::TypeSchema) -> AccessPlan`. `subject` describes the
type governed by the policy, while a separate target-resolved
`|layout|::Schema` describes its layout. Checking requires `plan` to run
effect-free and terminate under compile-time admission—no boundary services,
suspension, blocking, or unadmitted linear carriers. It may call ordinary
layout helpers and needs no layout argument or two-argument composition trait.
The returned plan is data, not a validation proof evidence record: validation verifies
exact schema/region correspondence, callable identity, operations, and reach,
and establishment checks the independent layout and supply join without
trusting intermediate calculations or asserted properties of the policy result.
Runtime range provenance proves that declared reach can access the region;
building a plan grants no reach and never edits a machine's reach row.

Every plan must state who may introduce its governed qualification—or, on a
`data` declaration's default domain, who may construct fresh values of that
carrier. `|access|::new_plan(@subject, issuance)` binds the semantic schema and
that choice. Plan constructors and view operations are ordinary machines in the
core `access` module (`use {omega}/language/core/memory/access.omg as access;`).
`AccessPlan` is plain data and owns no methods
([machines](../language/machines.md#static-declarations-and-explicit-state)).

```omega
data Issuance {
    case Only(routes: [|reflect|::CallableInfo]);
    case Unrestricted;
}

let plan: AccessPlan = |access|::new_plan(
    @subject,
    Issuance::Only { routes: [|reflect|::callable(choose_folder)] }
);
```

| Choice | Who may introduce the qualification or construct fresh values |
| --- | --- |
| `Issuance::Only { routes: [first_route, second_route] }` | Those exact routes. |
| `Issuance::Only { routes: [] }` | Nobody. Existing values still move, lend and forward. |
| `Issuance::Unrestricted` | This policy adds no issuer restriction. |

No valid plan omits this choice. Because `Only` is the first case, a zeroed
`Issuance` or a plan record built with `..` admits nobody—no omitted field or
zero default selects `Unrestricted`. No later operation can set or widen
issuance. `Unrestricted` adds no restriction and removes none: restrictions
inherited from a parent domain or another policy still apply under the
intersection rule below. Predicates and resource obligations apply under every
choice.

Core provides convenience policies for common single-axis and automatic-cleanup
declarations, placing their routes directly on the `data` or `domain`
declaration:

```omega
domain Folder::Writable
    access IssuedBy<|reflect|::callable(choose_folder)>;

domain Handle::Open
    access IssuedByAny<2, [|reflect|::callable(open_file), |reflect|::callable(open_directory)]>;

public data Transaction [linear]
    access ConsumedByAny<2, [|reflect|::callable(commit), |reflect|::callable(rollback)]> {
    id: u64;
}

public data Ticket [linear]
    access DroppedBy<|reflect|::callable(drop_ticket)> {
    number: u32;
}
```

| Convenience policy | Plan produced |
| --- | --- |
| `IssuedBy<const Route: \|reflect\|::CallableInfo>` | `Issuance::Only { routes: [Route] }`; no reader, writer, consumer, or cleanup rules. |
| `IssuedByAny<const COUNT: u64, const Routes: [\|reflect\|::CallableInfo; COUNT]>` | `Issuance::Only { routes: Routes }`; no reader, writer, consumer, or cleanup rules. |
| `ConsumedBy<const Route: \|reflect\|::CallableInfo>` | `Issuance::Unrestricted`; `allow_consumers([Route])`; no reader, writer, or automatic cleanup rules. |
| `ConsumedByAny<const COUNT: u64, const Routes: [\|reflect\|::CallableInfo; COUNT]>` | `Issuance::Unrestricted`; `allow_consumers(Routes)`; no reader, writer, or automatic cleanup rules. |
| `DroppedBy<const Cleanup: \|reflect\|::CallableInfo>` | `Issuance::Unrestricted`; `allow_consumers([Cleanup])`; `auto_cleanup(Cleanup)`; no reader or writer rules. |

Each convenience policy is an ordinary named `AccessPolicy` implementation.
Because issuance, reads, writes, consumption, and automatic cleanup are
decoupled, `IssuedBy` and `IssuedByAny` restrict only establishment (`as +Domain`
or fresh construction) without blocking later field writes or consumption;
`ConsumedBy` and `ConsumedByAny` restrict only consumption/retirement without
enabling automatic scope-exit cleanup; and `DroppedBy` both enables automatic
scope-exit cleanup and restricts dismantling/retirement to that cleanup
machine. A declaration that combines multiple axes—for example, restricting
issuance alongside multiple consumers, or combining automatic cleanup with an
explicit unwrap consumer—implements an ordinary `AccessPolicy`. Each descriptor
is [descriptive data](../language/reflection.md#typed-declaration-selectors):
the policy neither calls the machine nor re-reflects on the descriptor, and
normal route validation applies unchanged.

Aside from issuance, a fresh plan adds no caller restrictions, selects no
automatic cleanup, starts with empty extra reach, and invents no backing
capabilities. Omitting a policy—or omitting its reader, writer, or consumer
axis—adds no restriction on that axis rather than denying all access (except
that selecting `auto_cleanup` requires an explicit consumer rule authorizing
the cleanup target). That default says nothing about whether the carrier, loan,
observation contract, or backing supports an operation, and an unspecified
observation never manufactures Stable, External, or Atomic supply; the ordinary
carrier and source contract still governs.

<a id="access-rule-subjects"></a>

**Reader and writer rule subjects.** `|access|::allow_readers` and
`|access|::allow_writers` accept the same three forms for their second argument,
shown here for `Account`:

```omega
|access|::allow_writers(@mutable plan, subject, writers);
|access|::allow_writers(@mutable plan, |reflect|::field(Account::balance), writers);
|access|::allow_writers(@mutable plan, |reflect|::fields(Account), writers);
```

1. Passing the policy's `TypeSchema` restricts the whole subject, including a
   scalar such as `u32`; the schema must match the plan's governed type
   application.
2. Passing a `FieldInfo` restricts that single field after the plan verifies
   its exact correspondence to the governed subject.
3. Passing a collection of `FieldInfo` applies the rule to each selected field
   (all fields or a subset). An empty collection adds zero rules: specifically,
   `|reflect|::fields(u32)` selects zero fields, so restricting an integer
   requires passing its schema.

Each caller list holds `|reflect|::callable(...)` descriptors naming exact
machines or trait machine requirements. Field identity follows the
[field enumeration contract](../language/reflection.md#field-enumeration).

A caller list names alternative authorized callers: an empty list admits nobody
on that subject or field, while omitting a rule adds no restriction on that
axis. Whole-subject rules cover structural subplaces. Parent, child, repeated,
and independently inherited rules intersect—construction order never restores a
permission, and adding a caller in a later rule is not an override. Field-only
rules are valid without a whole-subject row, and normalization keeps no
restriction separate from an explicit empty set. A constructor may initialize
fresh storage before qualification, but replacing an entire governed object is
a write to its affected fields, not fresh establishment exempt from policy.

A policy can attach per-region observation demands using the Stable, External,
and Atomic forms below. Calling `|access|::observe(@mutable plan, field, behavior)`
records a demand; it grants no authority to satisfy it. Atomic calls use the
same reader and writer lists with no extra atomic caller allowlist: loads need
read permission, stores need write permission, and read-modify-writes need
both. Operation and backing contracts independently check supported atomic
operations, ordering, and custody.

<a id="consumer-and-cleanup-rules"></a>

**Consumer authorization and automatic cleanup.** Consumption and scope-exit
cleanup govern the subject as a whole:

```omega
|access|::allow_consumers(
    @mutable plan,
    [|reflect|::callable(end_lease), |reflect|::callable(into_parts)]
);
|access|::auto_cleanup(@mutable plan, |reflect|::callable(end_lease));
```

- `|access|::allow_consumers(@mutable plan, callers)` restricts who may
  dismantle or retire the governed subject. Each entry names an exact concrete
  machine or trait machine requirement. An empty list `[]` admits nobody;
  omitting `allow_consumers` adds no consumer restriction (except when
  `auto_cleanup` is set). Repeated, parent, child, and conjoined-domain rules
  intersect regardless of order.
  - On a `data` declaration's default domain, consumer authorization gates
    dismantling the carrier with a complete consuming pattern
    (`let Type { ... } = move value;`). Intact whole-value moves and transport
    remain allowed everywhere, while partial moves (`move value.field`) reject.
    Implicit scope-exit discard of an affine or copyable value also rejects
    whenever consumer authorization is active without an eligible
    `auto_cleanup`.
  - On a named `domain`, consumer authorization gates retiring that domain via
    `-Domain` (`value as -Domain`) and dismantling an owned value carrying that
    domain (which requires authorization under every applicable consumer rule).
  - Like `Issuance::Only`, consumer authority is exact-declaration authority:
    an authorized consumer does not delegate consumption permission to unlisted
    helpers (though once it dismantles the subject, its components obey their
    own ordinary ownership and policy rules).
- `|access|::auto_cleanup(@mutable plan, cleanup)` selects the single static
  cleanup machine the compiler invokes automatically at owned death edges
  ([automatic cleanup](../language/domains.md#domain-selected-automatic-cleanup)).
  - Only the carrier's owning package may select `auto_cleanup` on the default
    domain or on a domain attached to that carrier.
  - Plan validation requires `cleanup` to be authorized by the effective
    normalized `allow_consumers` set (so no caller outside the consumer set can
    bypass automatic cleanup by dismantling the value or stripping the domain).
    Selecting `auto_cleanup` without an explicit `allow_consumers` rule that
    includes `cleanup` rejects at plan validation.
  - Under inheritance, aliases, and domain conjunction, at most one distinct
    resolved cleanup application may be selected: identical resolved
    applications merge into one, while differing selections conflict and
    reject.
  - The chosen callable must satisfy the
    [cleanup contract](../language/ownership.md#consumers-and-cleanup) for the
    governed subject's instantiated type from `subject: TypeSchema`.

`Accessor<Value>`, `AccessPolicy`, `AccessPlan`, `LayoutPlan`, `FieldInfo`, and
`CallableInfo` are core library names subject to ordinary name resolution and
imports, not keywords. Domain-qualified values and views provide restricted
projections and checked operations.

Ordinary `@Value`, `@mutable Value`, and `@write Value` loans plus domain access rules are
enough whenever whole-value loans and ordinary projections express the needed
operations. Use access policies for field-specific operations, exposure, and
observation behavior. Access or mutation outside Omega's ordinary loan
discipline requires an external or atomic backing contract and never justifies
fabricating ordinary readable or mutable references. Cooperating Omega threads
alone do not require an access policy.

Backing authority comes from two sources:

- Ordinary RAM views keep the lender's existing loan and compatible Stable
  supply. They need no provider admission and cannot strengthen that loan.
- Boundary-backed views rely on exact admitted provider evidence: `Backed`
  from acquisition or installed entry, `ResourceProfile` from supply, and (for
  device views) schema correspondence with datasheet/platform provenance. Build
  accepts boundary requirements and selects providers, and package acceptance
  records those trust decisions. A boundary may supply an already-established
  view or qualified backing to establish one.

Neither route waives content validity, resident custody, lifetime, or
operation-specific obligations. Checking verifies policy evaluation and the
demand/supply join against actual evidence; constructing plan data never
proves it.

Semantic region IDs bind exact owner, type application, member, and schema
revision, mapped by checked correspondence onto the separately validated
layout; multiple physical fragments of one field stay one semantic field.
Effective operation decisions cover every runtime field once the carrier/source
contract and all restrictions compose—omitted caller rows do not leave missing
physical coverage. Erased bindings keep semantic and custody identity without
receiving a physical transfer key or event. Compact coordinates are report-only.
Private bootstrap capacity never enters source semantics or normalized
identity; overflow rejects rather than truncating the plan.

| Field access | Requested operations |
| --- | --- |
| `Inaccessible` | None. |
| `Stable(read, take, write, swap, exposure)` | Independently permitted ownership-aware operations. |
| `External(read, write, exposure)` | `read` is `None`, repeatable `Read`, or destructive `Take`; write is one complete admitted transfer. |
| `Atomic(operations, exposure)` | Only the listed atomic operation families. |

Exposure is `Exported` or `BindingPrivate`. `BindingPrivate` restricts naming
and issuance to the access-policy package, not range authority. Holding a
public accessor can still satisfy generic bounds. Copyability, cross-activation
sharing, and counted permits govern duplication, concurrency, and bounded
delegation independently. A valid range holder may establish another
interpretation, but cannot name or issue another package's private accessor.

`ResourceProfile` records immutable admitted supply across disjoint normalized
offset/length regions; uncovered bytes support nothing. Each region carries
independent Stable, External, and Atomic capability slots plus reach:

| Supply | Alternatives |
| --- | --- |
| Stable | None, read, write, or read/write. |
| External | None, or read behavior (none/repeatable/destructive), whole-container write permission, and width/alignment transfer rules. |
| Atomic | None, or width/alignment rules with exact operation sets. |

Capabilities can coexist: Stable RAM may also offer conservative External and
explicit Atomic access, while MMIO typically offers External only. Protocols
such as W1C, posted-write completion, FIFO coherence, locks, and DMA completion
are not profile fields. Profile data becomes authoritative only when a
selected-provider receipt binds its normalized value to the qualified range,
rights, and provenance. Consumers obtain that receipt via qualification, never
a caller-supplied profile. Subrange profiles intersect the parent interval and
only attenuate rights, reach, and operations; they never add capabilities.

## Compatibility

Plan validation checks layout, representation, legal transfer derivation,
requested operations, widths, and reach. Every transfer at field offset `offset`
with alignment `alignment` requires `base mod alignment = -offset mod alignment`. Power-of-two constraints
combine only when residues agree modulo the smaller alignment, with the larger
modulus winning; conflicting fields reject before deployment. Admission checks
the remaining base condition against actual geometry or a provider alignment
guarantee.

Compatibility requires interval containment, exact transfer width, absolute
alignment, operation and reach subsets, and matching observation semantics:

- Stable supply can satisfy conservative External demand; External cannot
  satisfy Stable.
- Atomic requires an explicit matching rule.
- Reads require total decoding, stable validation, or admitted content-validity
  evidence.
- Writes require encoding for every admitted value or proof the concrete value
  fits, with no silent narrowing or compiler-invented fitting domain.

Stable exclusive bitfields may use bounded read-patch-write. External writes
must cover a full admitted container or use an explicit provider masked
operation. Atomic set/clear may use an admitted fetch, but ordinary assignment
never hides a retrying compare-exchange loop. A narrow External field may read
one container snapshot and project bits, whereas a field wider than one
admitted transfer needs an authored protocol. Shadows are valid only when
software owns every rewritten bit.

A separate admitted schema-correspondence fact links the nominal access policy
to the actual provider or device, keeping datasheet/platform provenance.
Revision checks may condition this fact on an observed ID only when
observation, grant, access plan, and stable device instance all agree.
Compatibility alone does not prove the schema matches the physical device.

## Establishment and retirement

An access-qualified value or view interprets one exact qualified owned backing
or ordinary borrow without adding authority. There is no source `ExtentLoan` or
accepted-admission object. Weakening a borrow to an unqualified address/length
record drops `Backed` and cannot establish an access view. Ordinary owned RAM
stays ordinary `Value` and lvalue borrows, while access views preserve the
selected field policy and exact source authority.

Ordinary shared, mutable, and write-only loans may establish a domain-qualified
view with no stronger authority than their source. Resident backing keeps its
exact `Backed & Resident<Placement, Value>` (or ordinary-RAM
`Resident<AddressSpace, Access, Value, addr>`)
custody. These routes keep separate source polarity, establishment evidence,
and custody contracts; none of them acts as a permission-granting cast. Across
explicit-policy `Resident<Placement, Value>` and its custody and evidence families,
`Placement` is the canonical domain-qualified type: for
`domain Word::Placed access WordAccess;`, use `Word in Word::Placed`. A
transparent alias like `data WordPlacement = Word in Word::Placed;` names the
same index, whereas a second domain on `Word` has a different index even if it
picks the exact same `WordAccess` implementation, plan, and layout. Forwarding,
viewing, and extraction preserve that distinction.

Ordinary [structural matching](../language/generics.md#canonical-domain-index-matching)
may recover `Placement` from a typed argument or expected result, but a policy
implementation or evaluated plan cannot select a domain in reverse. Matching a
type index establishes no live backing, field permission, or loan; the
independently selected layout and access evidence stay on the occurrence.

Ordinary Stable field projection stays ordinary projection under the policy.
External and Atomic views use restricted accessors wherever ordinary field
loans would falsely promise stable exclusive backing; qualifying `Value` never
turns hardware mutation into an ordinary exclusive reference. Mutably borrowing
a view descriptor neither enables a denied field operation nor proves exclusive
device ownership, and there is no unwrap to unrestricted `@mutable Value`. Casts
keep access and observation restrictions even inside an invariant window, since
a window relaxes predicate checks rather than authorization. An ordinary lender
regains its original access only after the entire temporary qualified loan
cohort ends.

| Family | Meaning |
| --- | --- |
| View | Interpret already-established content. |
| Initialize | Encode an owned `Value` into exclusive `Vacant` Stable storage. |
| Validate | Inspect Stable content using one structurally checked static validator. |

Each family has separate borrowed and owned operations: rejection ends the
borrowed loan or returns the owned backing unchanged. Provider-specific open or
adopt establishes its external qualification first, then uses the matching
view. Omega has no generic adopt, cast-authorization registry, or
initialization expanded into device programming. Validation establishes
representation and predicates, not custody or uniqueness. Non-resident view and
validate reject represented non-copy fields, which require initialization,
existing resident custody, or an admitted transfer.

A static validator's complete structural machine contract includes inputs,
result, guarded guarantees, effects, crashes, and termination where applicable.
Specialization calls that exact machine directly—never a retained foreign
callback—and records its identity and derivation in occurrence provenance.
Dynamic validation rejection preserves the validator's declared error sum as
typed data, never an opaque number, string, or generic `InvalidContent` code.

`Resident` owns one complete live `Value` over the exact placement
range—including padding, transfer footprint, and every non-runtime Type field.
For explicit non-default or device access policies it carries `Placement`
(`Resident<Placement, Value>`); for ordinary addressable RAM, native placement
is implicit (`Resident<AddressSpace, Access, Value, addr>`) while preserving exact
address space, access rights, layout, and access obligations. Its invariant
type indices provide semantic identity, while addresses, revisions, mappings,
and claim occurrences are dynamic evidence. Residency cannot be weakened away
and is mutually exclusive with `Vacant`. Ordinary backing split and merge
reject resident content: object extraction uses access-view partial-move state
rather than an inferred multi-object algebra. `Vacant` means no established
live value occupies that range; it says nothing about zeroing (`ZeroFilled` is
a separate type index), readability, allocation strategy, or capacity, and
cannot be inferred from the absence of an active view.

[Indexed erased linear custody](indexed_custody.md) (`Each<Domain, Obligation>`)
provides the runtime-count and sparse-domain counterpart: composing
`Each<occupied, Resident<AddressSpace, Access, Value, base + index * stride(Value)>>`
with [core memory transitions](memory.md#placement-views-and-bulk-transitions)
realizes dense or sparse runtime-sized residency in ordinary library code
without compiler-hardcoded container layouts, while ordinary backing splitting
stays restricted to vacant content. Unit conversion (`Each::from_one` /
`Each::into_one`) must preserve resident field-view, footprint, `AddressSpace`,
`Access`, and non-runtime custody rules.

Protected qualifications must declare their authorized routes under
[ordinary domain rules](../language/domains.md#declaration-and-membership).
A carrier being linear confers no implicit route restriction, and neither the
names `Vacant`, `Resident`, nor `Backed`'s establishment rules
protect an empty domain: a bare `domain Vacant;` would be freely introducible
and would not enforce custody. Core declarations and checked operations encode
that contract directly rather than using a carrier-wide exception.

All `Resident` instantiations share one route set: initialization derives it
from `Vacant` plus an owned `Value`, and `ResidentContentTransfer<Placement, Value>` introduces
it only at an installed or provider-issuance occurrence with its receipt. View,
loan end, and resident-preserving retirement only forward existing custody.
Establishing `Vacant` likewise requires an authorized operation proving no live
content remains, or transferring existing vacancy evidence through a checked
operation. Route authorization alone proves neither vacancy nor residency;
predicates and custody obligations stay separate.

Non-runtime Type fields use an ordinary authored custody record `Custody` with one
named implementation of `AccessCustody<Custody, Placement, Value>`. Agreement checks canonical
field paths, types, multiplicities, and the evaluated plan's representation and
custody decisions without granting storage, content, provider, or domain
authority. Case-dependent custody requires an authored machine that classifies
first and transfers the chosen authority—no ambient matching or
call-site-generated conformance is allowed.

`AccessOutcome<View, Returned, Reason>` reports dynamic establishment outcomes.
Borrowed rejection returns custody and ends the loan; owned rejection returns
the moved backing carrier and non-runtime `Custody` unchanged. Every moved Type
input must end up
embedded in the view, returned, or consumed by a named authorized operation,
and every borrow must be kept or released. Checked `ensures` facts establish no
custody disposition, and missing outputs never prove consumption. Statically
known plan, supply, or rights incompatibilities reject at compile or
installation time instead.

Borrowed initialization builds and destroys the resident inside the exclusive
borrow, returning the lender from `Vacant` back to `Vacant`. Owned retirement
returns either `Backed & Vacant` after destruction or move-out, or the
original `Backed & Resident<Placement, Value>` claim intact. Borrowed resident retirement
ends only that loan, and provider-owned content returns to its provider.
Partially moved views must refill holes or dispose of every remaining field
before retirement. In-place migration takes the full old value, reaches
`Vacant`, and then initializes the new one; incompatible footprints require a
different range.

A partial-view crash frontier keeps range, resident lineage, live/moved/vacant
paths, non-runtime custody, active operation, and provider dependencies, proving
neither `Vacant` nor `Resident`. Reclamation requires structural isolation plus
admitted reset, recovery, quarantine, or custody exit; otherwise the range
stays abandoned.

Package-aware domain-policy discovery resolves exact domain, policy, and schema
identities under ordinary visibility and direct-dependency rules. Local use
never forces publishing a declaration just for an erased shell. Public
interface exposure and the private-route metadata exception follow domain
rules. Operation visibility matches exact exposure, binding-private access
stays inside the policy package, and statement operations keep their exact
generated target. Matching spellings never launder private declarations through
reflection or source-free artifacts.

## Occurrences and views

Terminal Psi neither serializes a concrete address as authority nor re-resolves
source fields, qualified type `Placement`, or resident type `Value`. An `AccessOccurrenceId`
binds the qualified root occurrence, normalized domain access plan,
independently validated layout and semantic-to-physical correspondence,
provider/profile receipt, mapping and revision, range, lifetime, and boundary
reach without an address.

`TerminalAccessViewPlan` passes that checked join to consumers rather than a
source-level `AccessPlan`. Renaming an implementation identifier never requires
a new wire tag or digest; the encoding contract defines serialized fields and
canonical commitments independently.

A separate `ResidentClaimId` names owned dormant content:

| View | Establishment | Resident-preserving retirement |
| --- | --- | --- |
| Owned | Transfer the dormant claim into one temporary access occurrence. | Return the same dormant claim. |
| Borrowed | Establish a loan naming exact parent claim, range, polarity, and lifetime. | Release the loan; do not remint custody. |

Installation metadata describes the demanded binding, and the installer must
consume the matching provider receipt and custody; metadata alone is not
authority.

Provider-backed Stable and Atomic resident lifecycles replay exact access plan,
profile/resource, observation, origin, lineage, geometry, provenance, era,
claim, and receipt relationships. Atomic borrowed views keep the lender's
authority—an exclusive borrow adds no Atomic permission. Rejection returns all
inputs or the active carrier unchanged.

## Projected events

Projecting operation-governed backing is pure and yields `Accessor<Value>`, not an
unrestricted lvalue, while ordinary Stable lvalues keep their domain
restrictions. `read`, `write`, `take`, `swap`, and the atomic families enforce
their exact operation requirements; holding an accessor of a given value type
grants none of them. No public primitive accepts an arbitrary base and offset.
A sealed operation authorization binds exact plan, receipt, loan, field,
geometry, observation, borrow polarity, lifetime, reach, and atomic ordering,
and specialization failure returns custody unchanged.

Each event carries its access occurrence, normalized `Placement`/`Value`, canonical field
key, normalized displacement and width, logical extent, physical effect
footprint, operation family, plan receipt, and applicable lifetime, revision,
reach, and custody identities.

The backend receives the bound base and displacement directly and must never
reevaluate layout or resolve names.

The closed access families are Stable read/take/write/swap, External
read/take/write, atomic load/store/swap, observing and non-observing decisive
or single-attempt compare-exchange, and the individual fetch families.

| Event | Effect |
| --- | --- |
| Pre-event specialization/installation rejection | Return all inputs unchanged; emit no access event. |
| Admitted write | Commit the write. A physical fault is a no-successor crash, not a program-visible write rejection. |
| Stable take | Transfer the exact resident field, leaving a structurally partial occurrence. |
| Stable swap | Return displaced custody. |
| External take | Advance the external content version and return a provider-provenanced whole snapshot. Introduce a content root only when the snapshot contract is content-bearing. |

There is no generic External swap; an authored provider exchange is a separate
operation.

Stable read cannot duplicate non-copy custody, Stable write requires discarded
content to be discardable, and swap returns displaced content. Stable mutation
requires plan permission plus both an exclusive active borrow and an exclusive
source borrow; reborrowing a shared-source view never upgrades authority. An
External write's exclusive accessor parameter serializes only that accessor
value, not the device or other views, so shared-source External views may
perform admitted complete transfers because Omega aliasing is separate from
external mutability.

Conflict checks use physical footprints: reads share, while destructive reads
and read-patch-write reserve the whole container, preventing logically disjoint
bitfields from taking overlapping exclusive RMW access. A destructive read
returns one whole owned snapshot before pure field projection and implements
`DestructiveRead`, not `Readable`. Granular accessor traits take explicit
ordinary parameters—`Readable<Accessor, Value>::read(accessor: @Accessor)`,
`DestructiveRead<Accessor, Value>::take(accessor: @mutable Accessor)`, and a
mutable accessor plus value for `Writable` and `Swappable`—where `Accessor` and
`Value` are ordinary trait parameters. Named implementations supply these
operations; accessor data itself satisfies no trait. Atomic families name their
argument types the same way.

External access guarantees a non-elided transfer at its declared width and
preserves relative External order within one region and activation, without
promising posted-write observation or completion (see
[device protocols](device_access.md)). Access primitives require stable
addressable lifetimes, finite compiler-owned non-suspending operations, and no
recoverable failure under the admitted contract. Demand-paged or truncatable
mappings, disks, streams, RPC, and device-only storage belong to fallible
services, not this view contract, and durability stays a protocol. A live view
holds a lease or claim blocking asynchronous revocation until retirement;
revocable mappings need a separate fallible provider protocol. View-to-view
recasts never establish access—request another view explicitly from the
underlying qualified authority.

Each atomic primitive has its own sealed core requirement shared by ordinary
atomics and accessors, taking a shared subject parameter and explicit
proof-static ordering. Only exact forwarding derives wrappers automatically;
other implementations need checked proof or admitted evidence. Every operation
must fit one admitted fixed width and alignment. Load requires copyability,
store requires the displaced value to be discardable, and swap preserves
custody. Affine or linear swaps require Stable-initialized resident ownership,
not just provider-opened device content, and cross-activation sharing also
requires resident transferability. Fetch operations must prove their exact raw
transition for every provider-reachable representation. Single attempts are
bounded, whereas retrying wrappers keep ordinary unbounded/unknown work
attribution.

## Atomic compare-exchange outcomes

Observation and attempt policy are independent axes: `Once` means
single-attempt, not non-observing.

| Operation | Result type and canonical cases | Resident requirement |
| --- | --- | --- |
| `AtomicCompareExchange<Value>` | `AtomicCompareExchangeOutcome<Value>`: `Mismatched(observed: Value)`, `Exchanged`. | Copyable `Value`. |
| `AtomicCompareExchangeOnce<Value>` | `AtomicCompareExchangeOnceOutcome<Value>`: `Mismatched(observed: Value)`, `Exchanged`, `Uncommitted(observed: Value)`. | Copyable `Value`. |
| `AtomicTryExchange<Value, Key>` | `AtomicTryExchangeOutcome<Value>`: `Mismatched(proposed: Value)`, `Exchanged(displaced: Value)`. | Affine or linear `Value` is allowed. |
| `AtomicTryExchangeOnce<Value, Key>` | `AtomicTryExchangeOnceOutcome<Value>`: `Mismatched(proposed: Value)`, `Exchanged(displaced: Value)`, `Uncommitted(proposed: Value)`. | Affine or linear `Value` is allowed. |

Because observing failure returns a copy of the resident, affine and linear
residents reject. Canonical outcome tags are `Mismatched = 0`, `Exchanged = 1`,
and (where present) `Uncommitted = 2`. The checked observing contract binds
exact field and resident type, unrestricted multiplicity, transfer width,
permission identity, and the closed result shape; a try-exchange-only field
gains no observing permission.

For non-observing operations, the copyable key and checked raw-transition law
decide comparison without building another owned `Value`. That law cannot discard
displaced custody: success returns it, and ordinary multiplicity decides
whether the caller may drop it. Key and encoding law stay call evidence rather
than runtime outcome parameters.

An independently checked join between a provider-backed request and a resident
contract compares the full access-plan structure, field key and width, claim,
occurrence, operation axes, and result shape, returning the non-clonable
request unchanged on rejection. That join is neither an attempt, result, source
call, provider selection/installation, nor Terminal/native lowering authority.

## Ordinary backing initialization

[Deferred-establishment recasts](../layouts/recasts.md#deferred-establishment-on-exclusive-storage-casts)
offer an ordinary exclusive-storage route to initialize a stricter shape
without bypassing a domain's access or observation plan. Only a legitimate
underlying storage claim with the required geometry, authority, and custody can
use that route. Opening a pending view never mints `Resident`, discards
occupied content, or infers `Vacant`—all declared establishment and
conservation rules still apply. Explicit access `Initialize` remains the route
for encoding into access-policy-governed storage.

## Generic provider demand

`ResidentContentTransfer<Placement, Value>` is one requirement schema, not an ambient
provider slot for every monomorph. Artifacts store concrete applications and
export symbolic ones. Final composition substitutes reachable arguments,
computes closed demand, and verifies the selected realization for every
application before installation binds the exact occurrences.

Separate provider slots are justified only when applications need independent
selection. Provider-asserted generic or family coverage and indexed
arity/string schemas establish no realization. Missing checked application
coverage rejects and grants no admission, resident custody, transfer, or
installation authority.
