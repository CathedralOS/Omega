# Domains and qualification

A domain attaches a static theory to a carrier without adding a runtime tag,
wrapper, hidden storage, or second object model. Predicate requirements,
semantic roles, lifecycle and access policies (establishment, reads, writes,
consumers, and optional automatic cleanup), and transparent aliases are
normalized independently. Multiplicity, conserved measures, and provider
evidence keep their own rules.

Qualification never changes storage representation, capacity, live length,
layout, or collection kind. `[u8; COUNT] in Domain` has the exact same `COUNT`-byte
fixed-array carrier as `[u8; COUNT]`: its `.length` is `COUNT`, and dropping `Domain` with a
cast changes no bits or geometry. A variable-fill owner must declare a
capacity and a live byte count;
ordinary accessors can then lend its live prefix as `@[u8] in Domain`.

## Declaration and membership

Requirement syntax follows
[unified requirement clauses](state_contracts.md#requirement-clauses).

Domain declarations end with `;` and take no body block. Both `domain`
declarations and `data` declarations (via their default domain) put predicates
in `requires` and put establishment, read, write, consumer, and automatic
cleanup rules in the policy named by `access`; operations are separate
machines. A domain with no `requires` clause stays distinct from one explicitly
requiring `true`; neither has an executable body.

Inside a domain's `requires` predicates and a data declaration's default-domain
`requires`, `self` refers to the constrained value:

```omega
domain Player::Alive
    requires self.health > 0;
```

`Player::` fixes the domain's carrier; in data predicates, the carrier is the
enclosing data type. Generic arguments substitute in both places. Membership
`candidate in AtMost::<8>` substitutes that exact candidate for `self`. Authors
pass no subject argument, and every declaration has one subject while keeping
generic parameters and lexical contract names in scope.

`self` is a logical subject—not a field, generic index, runtime parameter,
implicit borrow, move, receiver, or source of authority. It exists only inside
these predicates, cannot be rebound, and never enters separate machines or their
contracts. Predicate calls obey ordinary formation and evaluation rules, and a
predicate may not assume its own goal to justify a call, projection, or partial
term.

Domain and `data` declarations take no explicit subject parameter;
`domain Player::Alive(player)` rejects. Predicate-free declarations such as
`domain i32::Km;` carry no subject. Unqualified field names in data predicates
refer to fields, while `self.field` names them explicitly.

### Membership syntax

In an expression, `in` tests membership in a domain or a combination of
domains. Supply explicit arguments on each applied domain with `::<…>`.
This includes a complete proof fact, a clause in `requires` or `ensures`,
and each member of an `&` or `|` chain. In a type qualification, supply
domain arguments with `<…>` under the [type rules](generics.md#source-spelling).

```omega
domain<const Limit: u64> u64::AtMost<Limit>
    requires self <= Limit;

machine accept(count: u64 in AtMost<8>) {}

machine submit(enabled: bool, count: u64)
    requires enabled && count in AtMost::<8>
{
    accept(count);
}
```

`enabled && count in AtMost::<8>` groups as `enabled && (count in AtMost::<8>)`.
Omitting the arguments on a domain that takes none leaves the grouping
unchanged. Reject `count in AtMost<8>` as an applied membership test, even
when it ends a proof fact. A failed parse cannot turn the entire preceding
logical expression into the subject. Ordinary comparisons retain their grammar.

Use comparisons for numeric bounds. Write `lower <= value && value < upper`
for an exclusive upper bound and `lower <= value && value <= upper` for an
inclusive one. A [slice range](expressions.md#range-endpoints) cannot follow
`in`.

### Carrier-exact membership

A domain over `u16` classifies `u16` values only, never values of another
carrier that happen to hold the same number. Before substituting a candidate
into the predicate, the checker verifies that the candidate's carrier matches
the domain's resolved applied carrier. This holds across proof facts, contracts,
qualifications, and executable membership tests.

Given `domain u16::Small requires self <= 10;`, `7u16 in Small` is valid, while
`7u8 in Small` is ill-formed even though 7 fits both types. Convert explicitly
first: `(7u8 as u16) in Small`. Anonymous literals land at the expected carrier
as usual, but a suffixed or already-typed operand never re-lands for membership.
Cross-carrier numeric equality is a separate judgment and implies no domain
membership or conversion.

Carrier matching compares retained type/declaration identities with exact
generic substitutions and declared type equations—never matching domain names,
matching record fields, or erased mathematical values. The match checks the data
carrier, not identical qualification sets; predicate, domain compatibility,
access, provenance, ownership, and borrow checks all run independently.

A carrier-generic domain family binds its carrier separately at each use, and
sharing one definition never moves membership between carriers. Generic
constraints and type-classification metadata can restrict that carrier to
[integer families](numeric_values.md#integer-carrier-families). The checker
verifies carrier eligibility before checking value predicates: applying an
unsigned-only domain to a signed carrier is an invalid application, not an empty
domain. Neither a positive signed value nor matching bit widths substitute for
carrier eligibility. Valid applications keep distinct domain identities and
ordinary membership, establishment, and access rules. See
[generic carrier constraints](generics.md#integer-carrier-constraints).

Scalar interval bounds use ordinary propositions instead of a bracketed type
suffix. Put field bounds in data `requires` (including guarded case-payload
bounds), parameter bounds in machine `requires`, and result bounds in `ensures`.
Locals gain facts from initializers, guards, calls, and casts; a callee's
postconditions apply to its exact result even when stored in a bare carrier
local.

Domain qualification serves a distinct role. A parameter `value: Value in Domain` accepts
only an argument whose static type carries the exact named domain `Domain`, and gives
the body `value in Domain`. A caller holding only a membership proof attaches the
domain with a [domain cast](#domain-casts) (`value as +Domain`). Use qualification
when nominal identity, semantic roles, or establishment routes matter—do not
invent a domain just to replace an anonymous interval. Equivalent predicates
never merge distinct domain identities.

To publish a reusable named classification, declare a predicate domain and
accept or return its qualified carrier:

```omega
domain u64::AlignmentSize
    requires self >= 1 && self <= 8;
```

Return `u64 in AlignmentSize` when callers need that exact domain (ending the
body in `size as +AlignmentSize`); otherwise return plain `u64` with
`ensures result >= 1 && result <= 8` so callers can use those facts directly.

Data `requires` couplings, including case-conditional predicates, stay ordinary
[default-domain obligations](dependent_values.md#default-domains-and-zero-initialization).

```omega
domain i32::Positive
    requires self > 0;

public domain Reservation::Issued
    access ReservationAccess;

ReservationAccess satisfies AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> AccessPlan {
        |access|::new_plan(
            @schema,
            Issuance::Only { routes: [|reflect|::callable(Issues::issue)] }
        )
    }
}

domain i32::Km;
```

Every `requires` proposition must hold. A Boolean-returning validator is not a
logical declaration simply because it uses call syntax. Total, pure machines may
appear as denotational terms inside propositions under
[proof-term rules](../proofs/contracts.md), and checking qualification never
executes a validator. Executable validation is an ordinary machine whose
postcondition establishes a proposition after a successful call.

Each callable descriptor in a policy's establishment list names an exact trait
requirement or concrete machine as an authorized origin, not an invocation:

- Predicate-only domains require only proving their predicates.
- Routed domains also require exact authorized provenance, even when all
  predicates hold—including when the domain has no predicates at all.
- A domain with neither predicates nor routes imposes no predicate or issuer
  requirement: any valid `i32` can take `as +Km` without an owner grant.
  Predicate-free never means uninhabited.

The same policy adds independent reader/writer rules under
[domain-owned read/write authority](#domain-owned-read-and-write-authority);
leaving issuance unrestricted never waives read/write rules.

The same rule covers affine and linear carriers. Multiplicity governs value use,
not authority to add a qualification. A predicate-free, route-free tag can be
added to a linear value via `as +Domain`, transferring (not copying) the same value
while keeping its ownership, carrier validity, and inherited domain obligations.
Omitting an establishment restriction leaves issuance open rather than closing
it to everyone.

Establishment restrictions belong strictly to the domain's normalized theory,
including inherited routes and alias constituents. Neither carrier multiplicity
nor unrelated domains can add a restriction, and declaring a new domain over a
carrier never changes an existing domain's minting rules. No carrier-wide
custody flag or sibling-domain scan replaces declared establishment routes.

[Authority establishment](../resources/authority.md#establishment-routes)
governs route resolution, result and installed-parameter subjects, checked
versus admitted routes, and receipts. A domain's author has no ambient minting
privilege, and writing a result type or `ensures` creates an obligation rather
than evidence. Trait visibility controls who may conform; machine visibility
controls who may call a route. Requirement routes permit valid conformers under
their visibility and contract (with admission for boundary routes); exact
machine routes authorize only that named machine's invocation.

A public domain may authorize private requirements or machines visible to its
author. Their identities stay verifier-visible issuer metadata without letting
external callers select them, allowing public wrappers to return qualified values
while keeping issuance private. This
[limited visibility exception](../resources/authority.md#private-issuer-routes)
never exposes private carriers or relaxes public predicate/signature visibility.

Assignment, move, and allowed copy carry existing qualification between places
of the same declared type; constructing equal carrier fields does not. Mutation
invalidates subject-bound facts unless preserved or re-proved. Default-domain
obligations are checked at
[consumption points](dependent_values.md#invariant-windows), never assumed to
survive a write.

Establishment routes (`Issuance::Only` / `IssuedBy`) and writer rules
(`allow_writers`) are strictly decoupled: establishment governs who may
introduce a qualification, not later field writes on an already-qualified
place. Writing a field beneath a qualified place—or lending a mutable subplace
for change—retains the existing issued membership as long as the domain's
[writer access rules](../resources/access.md#plans-and-admitted-supply),
declared `requires` predicates, `Content` conservation, and borrow obligations
hold. A domain that wants immutable or writer-restricted fields after issuance
declares `allow_writers` in its `AccessPolicy` (passing `[]` to seal fields or
naming the issuer/writer machines explicitly). Replacing a qualified place with
a freshly constructed unqualified value, or stripping `-Domain` on a mutable
reference (which acts as an unwritten `+Domain` at loan end), still requires an
authorized establishment route.

### Visibility and foreign declarations

A carrier-qualified domain owns its visibility independently of its carrier. It
is private unless declared `public`, and publishing it never publishes a private
carrier. Public signatures must be authorized to name both declarations under
[package boundaries](../packages/boundaries.md).

Any package may declare a domain over a foreign carrier with no orphan rule or
carrier-owner veto. Foreign domains cannot alter the carrier's validity, expose
private layout, or modify another domain's establishment routes.

Select a foreign domain through its declaring file alias under
[ordinary import rules](modules.md#foreign-attached-declaration-paths); sibling
files, the carrier's file, and transitive imports never supply implicit
candidates. After `use {ui_policy}/screen/rules.omg as screen;`, write
`|screen|::Point::OnScreen` to name that file's public attachment. Another alias
for the same file names the same domain. Both the declaring package and the
carrier package must be accessible.

Domain owners and carrier owners stay independent in interfaces and reports,
including
[anonymous roots](../build/declarations.md#default-builds-and-anonymous-owner-identity).
Graph preparation assigns both identities before name resolution; an absent
package field never aliases a root with an injected library. Importing the same
declaration twice is not a collision, whereas distinct visible declarations
competing for the same carrier-qualified case, domain, or machine name reject
without inherent or import-order priority. An explicit file prefix pins the
owner before member lookup, and diagnostics list competing declarations inside
that owner.

Importing enables naming—never membership, minting, or implicit operator
changes. A value carrying a foreign qualification keeps its exact identity and
evidence without putting that domain into scope for lookup, granting extra
dependency reach, or exposing other extensions.

## Domain-owned read and write authority

Domains specify predicates independently and choose an ordinary access policy:

```omega
public domain Cell::Controlled
    access CellAccess;

CellAccess satisfies AccessPolicy {
    machine plan(subject: |reflect|::TypeSchema) -> AccessPlan {
        mutable plan: AccessPlan = |access|::new_plan(
            @subject,
            Issuance::Only { routes: [|reflect|::callable(create_cell)] }
        );
        |access|::allow_readers(
            @mutable plan, subject, [|reflect|::callable(read_cell)]
        );
        |access|::allow_writers(
            @mutable plan, subject, [|reflect|::callable(set_cell)]
        );
        plan
    }
}

public data Counter {
    cell: Cell in Controlled;
}
```

`access` lives on the domain rather than as a field-private modifier. Fields
can use qualified types, or a whole-value domain's policy can target a specific
field with `|reflect|::field(Type::field)` or apply a rule across a field
collection. See
[reader and writer rule subjects](../resources/access.md#access-rule-subjects).

Every plan [states its issuance](../resources/access.md#plans-and-admitted-supply):
`|access|::new_plan(@subject, issuance)` takes either `Issuance::Only` with exact
routes (empty list permits nobody) or `Issuance::Unrestricted`. Reader, writer,
and consumer lists are independent ceilings: omitting one leaves that axis
unrestricted by this policy (except that selecting `auto_cleanup` requires an
explicit consumer rule permitting the cleanup target), an empty list permits
nobody, and a nonempty list gives alternative exact callables. Allowing writers
never allows readers, issuers, or consumers, and allowing consumers never
allows reads, writes, or issuance. Whole-subject, field, inherited, and
repeated restrictions intersect regardless of order, and a field rule requires
no whole-object rule. Ordinary backing and loan authority still gate every
operation; permissive caller policy never manufactures backing or borrows.

An `AccessPolicy` computes its plan at compile time under the
[access-plan contract](../resources/access.md#plans-and-admitted-supply),
reading the semantic schema rather than a layout. The plan records observation
demands, exposure, consumer and cleanup rules, and required reach. Layouts
remain independently selected and checked against backing and custody at
establishment. Access policies attach to `data` default domains, named domains,
and views rather than wrapper types; external and atomic projections use
restricted accessors where an ordinary field loan would falsely promise stable
exclusive backing.

Access, consumer, and cleanup routes follow the same exact-declaration
resolution, requirement versus machine distinction, private-route exception,
and conformance rules as
[establishment routes](../resources/authority.md#establishment-routes). An exact
machine is authorized during its call; a requirement authorizes calls routed
through that requirement and its selected implementation, not unrelated direct
calls to a satisfying machine. There is no file-wide, package-wide, namespace,
carrier-owner, or same-trait privilege, and access policies alter neither
visibility nor package dependency authority. Reader and writer grants may be
delegated on borrowed arguments to checked helpers within the authorizing call;
issuance and consumer grants are exact-declaration authorities and do not
delegate to unlisted helpers.

### Governed subjects and operations

An access policy governs the specific qualified value or storage occurrence and
its structural subplaces, not every value of the carrier. A qualified field
protects that field; a qualified record protects all its fields. Following a
stored reference still obeys the referent's own authority and loans rather than
granting access to referenced storage. Adding a foreign domain never imposes a
policy on unrelated values or existing domains.

Reading contents—including discriminants, comparisons, codecs, and runtime
reflection—requires read authority. Modifying contents—projected writes,
whole-place replacement, and atomic stores—requires write authority.
Read-modify-write needs both, and operations returning or inspecting displaced
values also owe observation and custody checks. Operation semantics determine
required access, not whether a parameter spells `@` or `@mutable`.

An authorized route lifts only its own domain's restriction on that subject and
axis. It never creates backing, widens a borrow, breaks exclusivity, proves a
predicate, skips cleanup, or grants concurrent access—write authority never
makes an ordinary shared reference writable. Atomic shared writes require both
atomic authority and any domain write grant. Type/field metadata and already
proved facts are not runtime reads and cannot produce executable views. This is
an access-control rule, not an information-flow secrecy system.

### Establishment, transport, and helper calls

Fresh construction of a valid carrier happens before qualification. Issuance
checks carrier validity, predicates, provenance, and custody, then installs the
access policy; constructors do not need access to an already-protected value
before it exists. Existing governed storage cannot bypass its policy via
reconstruction, zero initialization, or an invariant window. Installing a policy
requires compatible live loans so no surviving alias keeps an access path that
violates the policy.

Moving an intact governed value carries its policy and custody along. An allowed
whole-value copy keeps the policy on the copy instead of exposing unrestricted
fields; compiler byte copying is not source observation. Borrowed projections,
extractions, terminal transfers, and generic substitutions all preserve subject
and policy bindings. Public field names and owning the enclosing record never
waive a field's policy.

Reading a copyable primitive through a reference still uses
[explicit dereference](expressions.md#explicit-dereference) and obeys ordinary
[copy rules](ownership.md); copyability grants neither read authority nor domain
removal. Removing a domain follows [domain casts](#domain-casts), and authorized
publication follows the result rules below.

Callers may pass a restricted value or reference to an authorized machine
without holding its read/write grant themselves, provided argument admission
proves validity, qualification, lifetime, and the required borrow. The
authorized call may then lend access on those exact subjects to ordinary helpers
via checked arguments and reborrows. Helpers need not be listed in the policy;
they receive only delegated access on those arguments, not ambient privilege
over other values. Bare parameter types, wrappers, callbacks, and indirect calls
never bypass argument admission.

Delegated access ends with the authorizing call and its loan lifetime. Helpers
cannot keep the grant after that scope closes, and suspension keeps ordinary
call/loan limits rather than extending them. Returning a restricted reference
carries the restriction along rather than granting unrestricted access. An
authorized reader may intentionally return an observed value under its result
contract; access policy does not promise confidentiality, nor does it prove a
mutex's exclusion, ordering, or payload-custody protocol.

### Temporary qualified views

A policy attached only to a temporary borrowed view governs that loan and its
descendants without permanently installing a policy on an unqualified lender.
Ordinary qualification, provenance, carrier, and loan rules still apply: if the
domain has establishment routes, forming the view requires exact authorized or
existing evidence—never minted by a reference annotation or cast.

Every surviving copy, alias, reborrow, returned reference, and same-carrier cast
from that view keeps the loan and its access restrictions. Casting away a
non-owning qualification drops the displayed domain without ending the loan or
widening access to governed backing, so a bare returned view cannot launder
restrictions past the issuing call.

Once the entire qualified loan cohort and all descendants end, ordinary
[loan restoration](../terminal-psi/loans.md#reborrow-lineage-and-access)
restores the lender's prior access, subject to remaining custody and invariants.
This ends the temporary view rather than removing a domain; returning from a
call is not enough if a derived view escapes.

Policies already installed on the owner, a field, or another governed occurrence
stay untouched. Ending a temporary view never clears an independently governed
value's policy, mints membership, or discharges a resource claim. Intact-value
transport and observed-result rules still apply.

### Composition and removal

Every applicable policy atom must permit the requested access. Entries within
one list are alternatives (disjunctive), while separate domains and inherited
policies intersect (conjunctive). Alias expansion keeps every constituent's
policy, and child domains never widen parent access. Normalization records the
exact read/write route sets, subject, and substituted indices in semantic
interface identity, making any route-set edit an interface change.

Dropping a displayed qualification never widens access. Bare or recast views
must keep the storage's access restrictions; any target or operation needing
broader authority rejects. This holds across by-value transport, byte views,
atomic-to-atomic recasts, and structural projections. `-Domain` never clears an
access policy just because `Domain` is non-owning or predicate-free, though dropping
a predicate or unit domain works whenever no access or custody obligation is
evaded. See
[recast authority](../layouts/recasts.md#access-authority-and-concurrent-observation).

Access policies add no runtime permission bits, wrapper types, newtype syntax,
or field-private modifiers. Mutex exclusion, ordering, and payload custody still
require their own checked protocols.

## Domain-selected automatic cleanup

An `AccessPlan` may select at most one static cleanup machine for an owned
qualified occurrence via
[`|access|::auto_cleanup`](../resources/access.md#consumer-and-cleanup-rules)
(or the core shorthand `DroppedBy<|reflect|::callable(...)>`). `auto_cleanup`
picks the operation the compiler runs at owned death edges—distinct from
`allow_consumers`, which states who may dismantle the carrier or retire the
domain explicitly:

```omega
domain Guard::Held
    access DroppedBy<|reflect|::callable(release_guard)>;
```

The carrier's owning package authorizes this selection. A `data` declaration
attaches the same `access` policy directly to its default domain:

```omega
data Guard<Value>
    access DroppedBy<|reflect|::callable(release_guard)> {
    value: Value;
}
```

These examples illustrate selection syntax, not complete resource designs.
Because `DroppedBy<Cleanup>` sets both `allow_consumers([Cleanup])` and
`auto_cleanup(Cleanup)`, no caller outside `release_guard` can bypass cleanup
by destructuring the value or stripping `-Held`. A type or domain that permits
both automatic cleanup and additional explicit consumers (such as an unwrap
operation) declares an `AccessPolicy` calling both `allow_consumers` and
`auto_cleanup`; plan validation requires any selected `auto_cleanup` target to
belong to the effective `allow_consumers` set.

The chosen cleanup machine takes the governed subject by value as its sole
parameter, specializes against the subject's concrete type and lifetime
arguments from `TypeSchema`, and must meet the
[cleanup contract](ownership.md#consumers-and-cleanup). Resolution is exact:
no overload guessing, trait search, or lookup by the name `drop`. There is no
`Drop` trait or boundary requirement.

For each owned subject, the compiler normalizes its default domain, inherited
domains, aliases, and combined qualifications, allowing zero or one distinct
cleanup application:

- If a parent selects none, a child may add one.
- Repeating the same resolved machine with identical substituted arguments
  merges into one selection.
- Any different machine or application conflicts and rejects; children cannot
  override inherited selections, and conjunction neither orders nor chains
  droppers.
- If combining domains intersects `allow_consumers` to a set that excludes the
  selected `auto_cleanup` target, plan normalization rejects.
- Generic selections must stay consistent under every substitution.
- Fields are independent owned subjects with their own access and cleanup
  plans, never conflicting with their enclosing record.

A selected cleanup machine must discharge all applicable domain, custody, and
loan obligations, including inherited ones. Selecting none allows ordinary
structural cleanup only where disposal is otherwise legal, never discharging an
open linear claim or consumer-restricted subject. Selection neither proves the
hook's preconditions nor grants read, write, or issuance authority. The owning
package's policy authorizes the plan, while linear terminal disposal must still
satisfy every ownership rule.

Moves and intact transport keep the access policy, cleanup selection, and
obligations. Alias expansion and domain removal never erase cleanup debt or
hide a selection conflict. Borrowing never authorizes disposing of the
referent. Cleanup belongs to the owned qualified subject, not to ambient
predicates the checker happens to know. Normalized machine identity and
substituted arguments are part of the domain's semantic interface, with no
hidden runtime domain tag.

## Refinement and executable membership

Domains classify values inside their carrier's normal validity and never allow
observing a value outside its default domain. Establishing membership requires
all carrier, predicate, and provenance obligations; a target qualification never
proves itself.

### Uninhabited domains

Well-formed domain declarations need not be nonempty. Contradictory predicates
and uninhabited generic specializations are valid even when trivially empty:

```omega
domain i32::Impossible
    requires self > 0 && self < 0;
```

This defines an empty classification, not a logical contradiction or axiom.
Ordinary predicate formation, name resolution, cycle, and compatibility checks
still run. Declaring a domain never asserts that a member exists or turns its
predicates into ambient assumptions.

Naming an uninhabited domain or qualifying a machine parameter with it is valid.
The body reasons under its hypothetical entry contract while callers must prove
that contract for actual arguments. Results proved under an impossible premise
stay conditional and never mint an inhabitant or discharge that premise at a
reachable call. Predicate-free authority domains keep their own route rules.

Nonemptiness is required only where an operation's contract demands an actual
value or witness—an index domain for a zero-length collection may be empty
without invalidating a generic definition. Construction, qualification, calls,
and default-domain establishment must still prove their obligations; zero
initialization and invariant windows give no exemption.

The compiler needs no general satisfiability solver or witness search. Proved
emptiness may trigger a warning or explain a rejected use, but is never a
declaration error. Writing literally `false`—as on core
[`Never`](data_and_literals.md#the-uninhabited-type-never)—signals intentional
emptiness and draws no warning. An unproved membership check simply rejects that
establishment without needing to distinguish emptiness from incomplete proof
automation. Failing on one candidate or exhausting search never proves emptiness,
and stronger proof automation must never reject a valid declaration just by
discovering a contradiction.

### Refinement and tests

`Root::Parent::Child` is a single-parent refinement of `Root::Parent` and inherits all parent
predicates. Reuse predicates from multiple parents explicitly via
`requires value in First & Second`; names create no separate classifier declaration.
Establishing a child also requires any routed provenance from its parent—nesting
a name never turns a routed parent into a predicate-only domain. Any type
carrying a child carries every ancestor, and adding the child in a
[domain cast](#domain-only-casts) accounts for those ancestors. Pure total
helper machines may appear as Boolean terms in predicates without replacing
general mathematical predicates with executable deciders.

`value in First | Second` asserts union membership; `value in First & Second` asserts both. Value matches
are ordered, so overlapping domain patterns are allowed and the first matching
arm runs. Each arm imports the matched domain facts without changing the
matched value's declared type, and every transition proves its target's
requirements. Matches without a wildcard over a known domain union must be
exhaustive. Unordered domain-union reasoning requires mutually exclusive
alternatives—a child and its parent are not mutually exclusive.

Executable domain tests require pure, finite, runtime-checkable predicates,
testing parent predicates before child predicates. Quantifiers, opaque proof
calls, and nonexecutable facts cannot become runtime tests; any test that cannot
establish membership rejects rather than adding a hidden runtime tag. For routed
domains, a predicate test still requires retained authorized provenance—neither
a passing Boolean test nor inherited predicates can mint it. Runtime testing
updates proof facts only; it changes neither the declared type nor operator
selection (use a cast to add the domain).

<a id="exact-coercion-and-erasure"></a>
## Domain casts

A cast alters membership only for domains it names directly or as ancestors of a
child it adds. Proofs, expected types, literals, calls, and joins never attach
or drop a domain. The rule is uniform across predicate-only domains, units,
arithmetic policies, and routed domains:

```omega
domain i32::Km;
domain i32::Positive
    requires self > 0;

machine previous(distance: i32 in Km & Positive) -> i32 in Km {
    let plain: i32 = distance as -Km -Positive;
    (plain - 1) as +Km
}
```

`distance` arrives carrying both domains. The first cast drops both by name.
Subtraction then runs on plain `i32` while `plain > 0` remains proved, so Exact
subtraction cannot overflow. The second cast attaches `Km` to the result.

Facts and attached domains are separate. `requires value in Positive`, a guard, or a
postcondition proves a fact about `value` without changing `value`'s declared type. Only
a cast changes attached domains, and operator/overload selection reads only
declared types and written casts.

`as` never runs user code, rounds, saturates, traps, allocates, reaches a
service, suspends, or fails at runtime. Every predicate and representability
check discharges before lowering. Unit scaling and policy-bearing conversions
are ordinary named machines or explicitly chosen operators, never conversions
discovered by `as`.

### Domain-only casts

A cast without a carrier (`value as =Kept -Dropped +Added`) keeps the carrier and accounts
for every domain:

| Entry | The operand's type | The result's type |
| --- | --- | --- |
| `=Domain` | carries `Domain` | carries `Domain` |
| `-Domain` | carries `Domain` | does not carry `Domain` |
| `+Domain` | does not carry `Domain` | carries `Domain` |

Entries apply simultaneously. Adding a child keeps each ancestor already present
and adds each missing ancestor at its exact application; explicit entries may
list the same actions in any order. Dropping an ancestor conflicts with keeping
or adding its child. Every other attached domain—including alias constituents
and compiler-owned domains—must be listed with `=` or `-`. The result carries
all retained and added domains.

The compiler rejects any unaccounted domain, duplicate explicit entry, `=Domain` or
`-Domain` for an absent domain, or `+Domain` for an already attached domain, naming the
domain in the diagnostic. Sibling children sharing an ancestor account for it
once. Every implicitly added ancestor owes its own predicates and issuer
evidence just as if written explicitly.

```omega
let both: i32 in Km & Positive = 5 as +Km +Positive;

let kilometres: i32 in Km = both as =Km -Positive;
let plain: i32 = both as -Km -Positive;

// Rejected: `Positive` is attached and not accounted for.
let lost: i32 in Km = both as =Km;

// Rejected: `Km` is already attached.
let again: i32 in Km & Positive = both as +Km =Positive;
```

"Carries" means attached to the static type, not merely provable. A plain `value`
with proved `value in Positive` does not carry `Positive`: write `value as +Positive`,
not `value as =Positive`.

`+Domain` checks the establishment rules of `Domain`:

| Domain | Obligation of `+Domain` |
| --- | --- |
| Has predicates | Prove them for this value. |
| Has neither predicates nor establishment routes | None beyond carrier validity; ordinary ownership rules still apply. |
| Has establishment routes | Retain exact existing or authorized evidence; a cast cannot mint it. |

`-Domain` discards no flow facts: after `both as =Km -Positive`, the value is still
known to exceed zero. Removal never increases authority: owned claims must be
consumed or transferred rather than cast away, stripping a domain whose
`AccessPlan` declares `allow_consumers` (including one selecting
`auto_cleanup`) requires the enclosing machine to be an authorized consumer of
that domain, and read/write access policies survive whenever needed to prevent
authority amplification (any view that cannot retain them rejects).
[Conserved measures](../resources/measure.md) govern resource
decomposition; multiplicity alone implies neither divisibility nor measure
projection.

Casts never infer relationships between domains. `distance as -Km +Degrees`
succeeds because both domains are predicate-free and route-free: it visibly
drops one unit and attaches another without converting numbers. Unit conversion
stays a library machine. Switching arithmetic policy affects future operations
only, never earlier results or stored bits.

Adding a child implicitly or with explicit ancestors yields the same type and
obligations. Removing a child can keep its parent, whereas keeping or adding a
child always keeps its ancestors:

```omega
domain i32::Positive::Small
    requires self < 100;

let small: i32 in Positive::Small = 7 as +Positive::Small;
let explicit: i32 in Positive::Small = 7 as +Positive +Positive::Small;
let positive: i32 in Positive = small as =Positive -Positive::Small;
let again: i32 in Positive::Small = positive as +Positive::Small;

// Rejected: keeping or adding the child conflicts with removing its parent.
let orphan: i32 in Positive::Small = small as -Positive =Positive::Small;
let conflict: i32 in Positive::Small = positive as -Positive +Positive::Small;
```

Naming an alias names its expansion: for `Socket::Usable` below, `-Usable` drops
both `Connected` and `Authenticated`, so the same cast cannot also name either
constituent.

A data type's default domain can never be removed. It belongs to the carrier, no
cast can name it, and every machine receiving that data type receives it in that
domain. Put any property a helper must receive violated into a named domain that
a [mutable view](#mutable-views) can drop and owe back.

### Carrier casts

`value as Target` converts the carrier through a unique compiler-derived exact
transformation—either exact widening or narrowing with proved representability—
without changing the mathematical value.

A carrier cast's operand must carry no domains. The cast may attach domains to
the result (`plain as i64 +Km` is shorthand for `(plain as i64) as +Km`) and
forbids `=` and `-` entries. Casts chain left to right, so moving a qualified
value across carriers writes three explicit steps:

```omega
domain<Carrier> Carrier::Metres;

let near: i32 in Metres = 5 as +Metres;
let far: i64 in Metres = near as -Metres as i64 +Metres;

// Rejected: each of these changes the carrier of a qualified value.
let raw_far: i64 = near as i64;
let kept_far: i64 in Metres = near as i64 =Metres;
let swapped_far: i64 in Metres = near as i64 -Metres +Metres;
```

Because membership is [carrier-exact](#carrier-exact-membership), the domain on
the new carrier is a distinct application established on that carrier; writing
removal and addition makes both explicit. A routed domain cannot be re-added
without its route, pinning its carrier.

For anonymous expressions, `as` to an integer type lands the full operand under
[numeric landing rules](numeric_values.md#fractional-intermediate-diagnostics),
allowing fractional intermediates while requiring an exact in-range integer
result and all target obligations: `((5 / 2) * 2) as u32` equals `5`, while
`(5 / 2) as u32` rejects. Already-typed carrier conversions and floating landing
obey their ordinary rules.

Cast targets never spell a whole qualified type such as `value as Target in Domain` or
`value as Target::Domain`; every domain change must be written as an explicit `=`, `+`,
or `-` entry.

### Literals and expected types

An expected type chooses the carrier for an anonymous literal, never inserting a
domain cast. Qualify a literal the same way as any other value:

```omega
let distance: i32 in Km = 5 as +Km;
```

Annotated `let` bindings, arguments, field initializers, returns, and branch
arms all obey this rule: the expression's static type must match the destination
domain set exactly. Arms and joins producing one value must agree on that exact
set; joins neither intersect nor weaken domain sets.

[Result-domain overloads](#result-domain-overloads) use the expected type to
pick among declared machines, each returning its own declared type with no
inserted cast.

### Operands

Builtin operators and comparisons—including suffixed
[policy operators](numeric_values.md#policy-operators)—accept unqualified
operands only, in executable code, `requires`, and `ensures`. A qualified
operand needs either a declared operator for its exact type under
[domain composition and operators](#domain-composition-and-operators) or an
explicit cast:

```omega
machine farther(left: i32 in Km, right: i32 in Km) -> bool8 {
    (left as -Km) > (right as -Km)
}
```

[Core policy-domain operators](numeric_values.md#policy-domains) explicitly
declare mixed qualified/plain arithmetic, comparison, and binary bitwise
signatures in both orders; plain variables match just like plain literals
without gaining a domain. Shift declarations accept either a plain count or a
count with any single core arithmetic policy regardless of the shifted value's
policy, while the shifted value alone sets shift behavior and result
qualification. These are exact declared signatures, not a general conversion
rule or license to drop other domains. Suffixed operators still require
unqualified operands.

Inside a domain's own `requires`, `self` has the underlying carrier without the
domain being defined, so `self > 0` in `Positive` is builtin `i32` comparison.
Indexing uses the same exact-signature rule for `[]`: a qualified collection or
index needs a matching declaration or a cast. Field projection and pattern
matching are not operators and keep their own rules. Named calls require each
argument's declared domain set to match its parameter exactly.

Explicit
[zero defaults](dependent_values.md#default-domains-and-zero-initialization) are
not literals; omitted fields establish at their declared types under normal
rules.

### Mutable views

A cast on a reference accounts for the domains displayed on its referent using
the same syntax: `@value as =Km -Positive`. Borrows bind tighter than `as`, so
no parentheses are needed. The cast keeps the referent, lifetime, and access
mode without changing the owner's declared type or default domain. Adding a
domain to a view follows [temporary qualified views](#temporary-qualified-views).
On a shared reference, any removal allowed by value is allowed with no
restoration debt because nothing can write through it.

On a mutable reference, `-Domain` is valid if and only if the lender could write
`as +Domain` on that place when the loan ends. Loan end acts as an unwritten `+Domain`,
checked by the same [establishment rules](#domain-only-casts) against whatever
the place then holds:

```omega
machine reset(target: @mutable i32) ensures $target == 1 { $target = 1; }
machine scribble(target: @mutable i32) { $target = 0; }

mutable trip: i32 in Km & Positive = 5 as +Km +Positive;

reset(@mutable trip as -Km -Positive);
// `Km` returns with nothing to prove. `Positive` is proved by `$target == 1`.

scribble(@mutable trip as -Km -Positive);
measure(trip);
// Rejected: `Positive` is not re-established for `trip` after `scribble`.
```

Every case follows directly from `+Domain`:

| `Domain` | Re-establishment when the loan ends |
| --- | --- |
| Has neither predicates nor establishment routes | Nothing to prove. |
| Has predicates | Prove them for the current contents. |
| Has establishment routes | Accepted only where `+Domain` is accepted, which is inside its authorized routes. Elsewhere the removal rejects. |

Any removal rejected by value stays rejected on a reference: owned claims,
consumer-restricted or auto-cleaned domains, and read/write access policies
cannot be cast off through a reference.
A domain kept with `=Domain` stays on the callee's parameter type, so the callee
maintains it on every write and the lender owes nothing.

Each dropped domain creates debt on the lender's place under
[invariant windows](dependent_values.md#invariant-windows) and
[contract-based repair](dependent_values.md#contract-based-repair). Until that
debt closes, the place cannot be used under the domain, passed where the domain
is required, or handed back to its owner. Either a callee postcondition or later
writes by the lender can prove restoration. An open debt at completion or
handback rejects, naming the domain, place, and removing cast. A callee that
drops further domains and lends again owes only what it dropped.

The owner's declared type stays unchanged throughout the loan, and exclusivity
prevents other observers while debt is open. Stale facts about prior contents do
not return; only fresh proof about current contents closes the debt. Exact
carrier casts apply to values only, never through references;
[representation recasts](../layouts/recasts.md) are separate and have their own
footprint and access rules.

### Slice element domain casts

On a borrowed slice, bracketing the domain entries targets the immediate element
type, letting a shared view drop a unit from its elements:

```omega
domain f32::Km;

machine plain_distances<'view>(samples: @'view [f32 in Km]) -> @'view [f32] {
    samples as [-Km]
}
```

The result borrows the exact same elements with the same lifetime, access mode,
order, length, and storage—no copy, runtime test, or per-element conversion.
Unbracketed casts govern domains on the slice itself; bracketed casts govern
domains on the element type while leaving slice-level qualifications intact.

Use ordinary [domain-only entries](#domain-only-casts) inside brackets:
`samples as [=Km -Positive]` keeps `Km` and drops `Positive` on every element,
and unaccounted element domains reject. Adding a domain requires its predicate
and any issuance evidence for every element in the view. Lookup checks the
immediate element carrier only, never searching nested types or discarding
access, cleanup, or custody obligations.

On an exclusive slice, [mutable-view rules](#mutable-views) govern its elements:
the lender must be eligible to re-establish any dropped domain and discharge all
restoration debt before handback. A callee that might overwrite a positive
element with zero must provide a restoring postcondition or leave the lender
able to repair it.

### Grouping

After `as`, `[` followed by a domain-entry marker opens a slice element cast
containing one or more domain entries up to `]`; other bracketed type forms such
as array types keep their existing grammar.

In the unbracketed form, `as` takes an optional carrier type followed by the
longest sequence of `=`, `+`, or `-` domain-path entries (requiring either a
carrier or at least one entry). Parsing never consults name lookup: a `+` or `-`
immediately after a carrier or entry always starts another entry, never addition
or subtraction. Parenthesize casts before arithmetic, as in
`(distance as -Km) + adjustment` and `(byte as u32) + 1`. Other operators keep
their existing precedence around `as`.

A cast yields a value expression; ordinary copy, move, and borrow rules decide
whether its operand stays usable afterward.

<a id="semantic-roles-and-operators"></a>

## Domain composition and operators

Owning an operator never changes a domain's identity, membership rules,
compatibility with other domains, or result-overload key. Predicates,
establishment, and access rules stay independent of operators defined in the
domain. Operator ownership implies no denotation/dimension role, and there is no
one-denotation limit.

One value can carry both units and a coordinate frame, or a unit and a size
predicate, even when both domains define operators. Forming, storing, or passing
that value never requires their operators to compose; missing or ambiguous
operators are reported only when an operator is used, while declaration-site
duplicate-signature checks stay active.

Domains remain compatible regardless of the operators they define, while every
domain still enforces its predicates, establishment, access, custody, and other
contracts. The core arithmetic-policy rule remains—at most one of `Wrapping`,
`Saturating`, and `Trapping` may qualify a type—as an explicit core policy rule,
not because they own operators. No general incompatibility keyword or
domain-role syntax exists.

An operator applies only when one declaration's instantiated parameter types
match the operands' complete static qualified types after alias expansion,
normalization, and generic substitution. Operators never compose automatically:
`Km & Wrapping` has no `+` just because `Km` and `Wrapping` each define one; it
has `+` only when a declaration explicitly takes that exact combined type and
defines the combined behavior:

```omega
machine + Km::add_wrapping(
    left: i32 in Km & Wrapping, right: i32 in Km & Wrapping
) -> i32 in Km & Wrapping {
    ((left as -Km -Wrapping) +% (right as -Km -Wrapping)) as +Km +Wrapping
}
```

Zero matches reject as a missing operator; multiple matches reject as ambiguous.
The compiler never picks a nearest candidate, drops a domain to match, or chains
unrelated operators. Operands may have different types, so a domain can declare
an operator taking one qualified operand and one plain operand:

```omega
machine > Small::greater(left: u16 in Small, right: u16) -> bool8
ensures result == ((left as -Small) > right)
{
    (left as -Small) > right
}
```

Adding this comparison to `Small` leaves types combining `Small` with an
operator-owning unit domain valid, though the comparison itself does not match
that combined type because its parameter names only `Small`. Uses need either an
exact combined declaration or a cast. Any combined declaration must prove its
own result contract; constituent operators and predicates provide no automatic
preservation.

`Wrapping`, `Saturating`, and `Trapping` fill the core arithmetic-policy role.
Their unsuffixed integer operators delegate to the matching
[policy operators](numeric_values.md#policy-domains); writing a suffixed policy
operator directly ignores qualification and attaches no policy domain.

Operator lookup reads declared types and casts, never flow facts: a proved
`value in Domain` or `requires value in Domain` on plain `value` selects nothing. The chosen operator
is fixed in the checked artifact so unrelated imports cannot inject competitors.
Predicates never synthesize operators. Every operator must publish and prove its
relational contract—merely promising a degree result in `[0, 360)` would wrongly
accept a machine that always returns zero. Proving locally that two policies
coincide on one bounded operation never makes them globally equal.

Standing ranges must hold at consumption points under the chosen operations,
while optional flow refinements may invalidate and require fresh proof. Policy
qualification itself has zero runtime cost, though subsequent arithmetic may
check or trap. Casting off the policy domain leaves a bare carrier whose
unsuffixed operators are Exact, with all safety checks in force. See
[numeric values](numeric_values.md) for numeric semantics and
[proof contracts](../proofs/contracts.md#mathematical-values-and-quantification)
for total proof formation.

### Result-domain overloads

Named machine and requirement calls can overload on their result domain. The
dispatch key is the complete normalized declared result-domain set—including
predicate domains, indexed applications, core policies, routed domains,
access-policy domains, and empty tags—after normal alias expansion and
inheritance. Operator ownership never enters this key: adding a comparison to
`Degrees` changes neither its key nor which overload callers select.

The expected result-domain set must match one declared set exactly; with no
expected result, lookup picks the empty set.
[Generic calls](generics.md#inferring-operand-types-from-a-generic-result) can
supply this expectation. Lookup never searches for provable predicates,
most-specific refinements, or nearest subsets, and flow facts or `ensures`
clauses add nothing to the key. Predicate and compatibility checks run only
after overload selection.

Equal normalized result sets on the same path and parameter signature reject as
duplicate declarations even with different predicates or guarantees. Distinct
named predicate domains keep distinct keys even when their predicates are
logically equivalent. Fixed operator tokens keep operand-directed selection
rather than result-domain selection.

Expected types select among declared machines only; they never add, drop, or
prove a domain. The chosen machine returns its own declared type, which must
match the destination exactly. To pick a plainer result and qualify it, write an
explicit [domain cast](#literals-and-expected-types).

### Composition and selection acceptance

Implementations must allow storing and passing values carrying two
operator-owning domains, both before and after adding a comparison to one of
them, whether their operator tokens are disjoint or overlap. Uses select the
unique declaration matching the complete qualified operand types, rejecting
missing or competing matches, and reject false result predicates independently
of operator selection.

Result-overload checks must distinguish operator-free named predicate domains,
keep selections unchanged after adding an operator, reject duplicate
alias-expanded keys, and choose only the empty domain set when no result type is
expected. Flow membership selects nothing. Selected operation identities and
full qualified signatures must survive checked artifacts, separate consumption,
Psi execution, and native lowering.

## Aliases and identity

```omega
public domain Socket::Usable =
    Socket::Connected & Socket::Authenticated;
```

A transparent alias is a nonempty, acyclic conjunction over compatible subjects.
Expansion runs before sorting, deduplication, and identity formation, so the
alias and its expanded atoms share one normalized identity; editing an alias
affects every published contract that uses it. Diagnostics report missing atoms.
Compiler-owned atoms may appear in aliases, and every constituent of a public
alias must be legal to publish for its subject. Adding or removing conjuncts
changes normalized requirements and guarantees, with compatibility checks
flagging affected callers, implementations, and consumers. A
[domain cast](#domain-only-casts) naming an alias accounts for every expanded
atom under that atom's own predicate, route, and custody rules.

The deterministic normalizer computes domain identity, semantic interface
identity, and specialization keys from the exact carrier, normalized domain
atoms, establishment and read/write routes, canonical indices, and alias
expansion. Stronger proof entailment may accept more programs, but never changes
identity or operator selection. Physical ABI stays the carrier's, while semantic
interface identity keeps the domain theory.

## Indexed families

```omega
domain<Carrier, const UNIT: Unit> Carrier::Quantity<UNIT>;
```

An indexed family binds its carrier and canonical proof-static index without
imposing carrier-wide arithmetic requirements or changing layout. Operator
conformances demand only the carrier operations they use, apply only to their
declared exact domain sets under
[domain composition and operators](#domain-composition-and-operators) (cast off
extra policy or predicate domains or declare a combined operator), and establish
surviving predicate facts via their guarantees.

Families can bind either a generic carrier or a fixed carrier with invariant
indices: `domain<Frame> Point::Coordinates<Frame>;` keeps `Point` as its exact
runtime carrier. Type indices compare by normalized type identity and substitute
structurally at generic calls with no implicit variance; const indices compare
by canonical value identity, independent of record-field source order.

One declaration owns the whole family's route set: instantiation substitutes
indices into those routes without adding routes or creating a per-application
registry. This type/const-index surface does not cover lifetime or
static-machine domain indices.

Closed index expressions evaluate under
[canonical static identity](evaluation.md#canonical-static-identities); open
indices preserve their selected operations and structure under the fixed core
profile. Matching an expected index generates a verification condition that
selected algebra laws and cited guarantees can discharge without renaming either
application.

Operations resolve through ordinary expression rules, including explicit
conformance selection—the domain chooses no hidden algebra and adds no `using`
clause. Canonical primitives get their fixed simplifications without user
conformances; for user operations, consumers request the laws they need and
callers pass checked conformances. Commutativity is not required to declare an
indexed family.

Qualified carriers like `u8 in Wrapping` and `u8 in Saturating` keep their
distinct identities and exact operation identities; predicate-only domains grant
no arithmetic law.
[Literal connections](../proofs/contracts.md#literal-linked-index-identities)
for user algebras prove compatibility without equating applications in
signatures or specialization keys, while core neutral-element rules can still
equate `Indexed<COUNT + 0>` with `Indexed<COUNT>` where licensed.

[Distributivity](../proofs/contracts.md#proved-index-compatibility) proves
compatibility without canonical expansion. Its default 64-term budget is set by
root Build proof-work policy, never a domain parameter. Unresolved checks report
missing evidence or exhausted budget rather than mathematical inequality, and
proved evidence carries through specialization and artifact consumption. Exact
conformance matching still uses keys, so share an expression or alias when
identical applications are needed.

Units, coordinate frames, currencies, tensor shapes, scales, and encodings are
library concepts, not compiler special cases. Erasing metadata never removes
scaling, range checks, or rounding from library operations. Runtime witnesses
and view geometry stay separate from static applications; see
[dependent values](dependent_values.md).

## Byte containers and encoding domains

Text separates byte containers, encoding-validity domains, and codec/operation
contracts. Views, fixed arrays, and owned byte collections keep their own
storage and lifetime rules, with no builtin `String` or `Bytes` type, encoding
intrinsic, or implicit encoding qualification. Quoted literals yield raw bytes;
explicit qualification must prove the library predicate even when known bytes
allow compile-time proof.

Encoding validation and preservation are ordinary checked library code.
Validation proves the predicate once, and later operations preserve it via their
contracts without rescanning: reading a byte cannot break an encoding, while
UTF-8 slicing must prove codepoint-boundary endpoints. Writes must preserve or
re-prove facts on modified places—including loan handback for
[declared local and field qualifications](dependent_values.md#lent-storage-retains-its-declared-domains),
even if a cast removed the encoding domain from the callee's view. An entry-only
fact on unqualified storage stays separate from a declared storage debt. An
abstract codepoint-text quotient is distinct from any byte encoding, and its
observers obey [quotient contracts](../proofs/quotients.md).

Fixed capacities never create separate meanings for one normalized byte-domain
name: declarations on different carriers may share a name only if their
normalized facts match, rejecting conflicting facts instead of picking by order.
Carrier capacity and representation stay independent of qualification. Building
a variable-fill carrier requires proof that its live byte length
fits capacity rather than truncating or deferring failure; raw `[u8; COUNT] in Domain`
stays an exact length-`COUNT` fixed array and never gains live-length storage from
`Domain`.

A validator can return a sum whose cases carry differently qualified views;
matching the success case imports its proved facts without re-validating. Wire
decoding yields structure and raw bytes by default, not encoding facts—schemas
can opt into encoding validation and include its failure in the decode outcome.
Selected [codec contracts](../layouts/codecs.md) own that validation and any
authorized provenance; valid encoding never proves external authority.
