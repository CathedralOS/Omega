# Conserved measures and custody

[Storage](storage.md) defines capacity and installed root introduction.
[Access policies](access.md) define resident views. Checking establishes this
evidence under the [fact-validity rules](../terminal-psi/fact_validity.md).
[Authority establishment](authority.md) defines qualified claim origins.
Production limits follow those fact-validity and measure-conservation rules.

## Library resources and language mechanisms

Library resources are ordinary data governed by declared multiplicity,
domains, loans, and contracts; their names add no special compiler rules. The
general language mechanisms are authorized qualification establishment,
[indexed erased linear custody](indexed_custody.md), and the compiler-supported
`Measure` projection and conservation interface below, which applies uniformly
to every resource that satisfies it.

Split and merge are ordinary checked machines. Each consumes its input claims
and proves the output qualifications, conservation equation, and loan rules.
Linearity alone does not prove resource conservation, and an equation over
carrier fields alone does not establish authority. Compatibility rules belong
in parameter types, domains, contracts, or explicit evidence—every relationship
a call relies on must be visible to the contract checker, never enforced by a
hidden resource-specific rule. Internal provenance IDs may stay erased and
private; they implement the general evidence rules, not extra library policy.

Common ancestry is not a general requirement for combining claims. Different
issuance occurrences or roots alone neither allow nor forbid combination: the
operation must justify the resulting authority without inventing backing,
widening rights, invalidating live loans, or dropping obligations. A library
may still require common ancestry explicitly when an operation needs it.
Combining already-established authority is a checked transformation, not fresh
external issuance just because multiple inputs merge into one output. Any
genuinely new backing or external authority still needs authorized boundary
evidence.

This boundary adds no new lineage predicate, runtime token, or measure algebra.

## Measure terms

Structural measure terms distinguish entry and current versions; this is not a
general historical-expression modality. Every `Measure` algebra is a
**cancellative separation algebra** (a partial commutative monoid with
cancellation, so `remainder` is unique when defined) providing `empty`,
`separate`, and `remainder`. Omega ships two compiler-supported decidable
theories—`Quantity<Unit>` and `IntervalSet<Space>`—and defers arbitrary
user-defined authority algebras until a concrete customer requires one.

| Term or row | Meaning |
| --- | --- |
| Measure projection | An exact owner-unique projection and its cancellative separation algebra. |
| `IntervalSet<Space>` | Canonical disjoint half-open intervals in one identified coordinate space `Space` (`empty`, disjoint union `separate`, difference `remainder`). |
| `Quantity<Unit>` | A proof-natural quantity in one identified unit (`0`, addition `separate`, subtraction `remainder`). |
| `separate(...)` | Variadic partial separation of compatible measures. |
| Containment, equality, remainder | Canonical relations/operations within the identified algebra. |
| Claim-frontier row | Measure introduced into or transferred out of checked custody. |

Report fingerprints support diagnostics and caches; neither a producer row nor
a matching compact identifier proves a measure theorem.

## Projection and algebra

A measure-bearing exact qualification may publish at most one owner-unique
conformance to core `Measure<Owner, Algebra>`, where `Owner` is the qualified
carrier and `Algebra` is the compiler-owned algebra. The selected machine
projects its subject into `Algebra`. Only the qualification owner can publish
this conformance, so other packages cannot reinterpret its resource denominator
by picking a different projection.

The projection body is restricted to a closed fragment: subject-field reads,
runtime-scalar embedding into proof mathematics, closed proof arithmetic, and
constructors of the chosen algebra. The compiler rejects branches, loops,
allocation, effects, hidden state, and arbitrary helper calls. Its canonical
symbolic expression and coordinate space or unit form part of the semantic
interface identity. There is no `measure(value)` intrinsic: contracts call the
exact projection machine, such as `Backed::measure(@value)`, naming the claim
explicitly when a carrier carries multiple qualifications.

`IntervalSet<Space>` holds finitely many disjoint half-open intervals with
proof-natural bounds in coordinate space `Space` (such as an address space,
logical slot index space, or interrupt-vector space). Normalization sorts lower
endpoints, drops empty members, merges adjacent intervals, and gives the empty
set one canonical form. `separate(...)` requires one coordinate space and no
overlap, returning the canonical union. `remainder(whole, kept)` requires
containment and returns the canonical difference, which may have multiple
intervals (a single interval is not closed under remainder). Equality compares
canonical forms. Address projections embed into proof integers before
converting proven nonnegative endpoints to naturals;
[core memory geometry](memory.md#backing-geometry-and-authority) permits a
one-past endpoint equal to the address bound.

A coordinate space `Space` is an ordinary type argument and may be an indexed
type, including one indexed by a runtime value under
[runtime index identity](../language/generics.md#runtime-index-identity-and-storage).
Two applications name the same space only if their indices share a canonical
value or are proved equal; `separate` and `remainder` reject mismatched spaces.
The index belongs to the projection's semantic interface identity like any
other coordinate space.

`Quantity<Unit>` holds a proof-natural magnitude in one exact unit. It tracks
fungible units—not delivery to specific destinations, claim identity, or
placement in a fragmented heap. Equal quantities never equate slots, addresses,
handles, custody, or lineage. Identity-specific operations also need an
identity-bearing or joint correspondence algebra, since the checker cannot
infer identity the program never modeled. Reports show the chosen algebra and
whether unit identity is inside its projection.

Adding a new algebra kind requires compiler support and a concrete customer;
packages cannot invent arbitrary authority-bearing compositions. Omega has no
fractional permissions: shared, write-only exclusive, and read/write exclusive
loans never split an authority into fractions. Non-measure-bearing claims keep
full identity, custody, and cleanup accounting; measure projections add
decomposition without replacing linearity.

When a program owns a runtime number of distinct erased linear obligations
rather than fungible measure, it lifts the same cancellative separation
algebras (`Quantity<Unit>` and `IntervalSet<Space>`) via
[indexed erased linear custody](indexed_custody.md)
(`Each<Domain, Obligation>`). Conservation (`Measure`) governs what may be
partitioned and recombined; `Each` tracks which individual erased linear
obligations survive those partitions without projecting an aggregate `Measure`
sum or weakening linearity.

## Source conservation contracts

`old(place)` refers to the callable-entry revision of an ordinary parameter or
its structural places. It is proof-only, copies no owned value, and is not
general historical quantification. `separate(first, second, ...)` is proof-only
partial n-ary algebra composition that generates compatibility and separation
obligations. Both are compiler-owned call-shaped operations that are erased
rather than executed or overridden by packages. With
`use {omega}/language/core/proof/foundation.omg as proof;`, a `Backed`
projection to `IntervalSet<AddressSpace>` can appear in a conservation clause:

```omega
ensures
    |proof|::Identity::<IntervalSet<AddressSpace>>(
        Backed::measure(old(@whole)),
        separate(
            Backed::measure(@result.left),
            Backed::measure(@result.right),
        )
    );
```

Identity compares canonical set elements while the underlying claim occurrences
keep separate authority and lineage; writing this clause proves neither
separation nor conservation.

Terminal tracks entry and current revisions on structural-place terms, sharing
revision identity with scoped facts and borrow proof evidence records. Paths
record exact roots, domain and projection identities, fields, fixed indices,
and cases without source-arena identity. An entry-claim binding independently
records its dense claim ID, projection, algebra, and structural entry place;
naming a partition input does not require an input/output equality.

For every measure-bearing claim kind, the frontier must prove:

```text
separate(entry measure, introduced measure)
    = separate(output measure, measure leaving checked custody)
```

This is general n-to-m conservation. Per-output containment and scalar sums are
not enough because children could overlap or leave gaps. Split and merge are
simply opposite directions of the same theorem. Introductions and custody exits
must be independently authorized frontier rows, not arbitrary algebra terms.
Every measure-bearing qualification is authority even when its projection
denotes no storage or device backing: an ordinary `as +Domain` cast never mints
fresh root measure (purely numeric ranges with no custody use ordinary domains
or predicates instead). Establishment proves the projection fits its backing,
accesses prove they fit the projection, transformations conserve it, and
terminal consumers account for every exiting remainder.

Inference handles identity-preserving moves, forwarding, and transparent
construction or extraction. Only the primitive changing a partition writes the
theorem; checked wrappers compose proved operations without restating it. A
checked body that authors the theorem proves it at normal return: each
projection evaluates the owner's normalized expression on subject fields,
`old(place)` reads the entry revision, and `separate` of quantities sums their
magnitudes with Exact fixed-width arithmetic read as its mathematical value.
Quantity partitions must sum to the consumed input. For half-open intervals,
nonempty pieces must abut without overlap and cover both endpoints of the
consumed interval; an empty piece contributes no points regardless of its base.
Every established claim has its own identity separate from its current path,
root lineage, measure, and permissions. Moving a place moves its claim subtree,
aggregate construction nests claims, and destructuring reverses it. Ambiguous
origin or outcome mapping rejects instead of guessing.

## Call conservation

A qualified input's measure subject binds the exact entry parameter and
structural claim, its entry revision, and the qualification owner's normalized
projection and algebra—independent of routes or producer schemas. Replay checks
its expression and carrier paths against the owner definition, so rewriting
both a schema and its fingerprint cannot shrink capacity. Carrier bytes or a
domain name alone establish no measure, and projected exits require checked
partition or remainder geometry.

Identity-preserving reshuffles are derived automatically. A
partition-composition row names the exact producing call, and validation checks:

1. Exact argument substitution and its relation to the call's structural operands.
2. An alpha-equivalent authored conservation guarantee on the internal callee
   contract or bodyless boundary declaration.
3. Exact result/returned-claim correspondence where a structural result is used.

The theorem becomes available only after the call succeeds—never before it or
on rejection or crash paths. Returned claims follow the
[call contract](../terminal-psi/calls_and_outcomes.md#normal-results).

At a partial bodyless boundary, Psi derives kept measure and the exact
remainder. The provider may admit taking custody of that remainder, not the
partition arithmetic itself. External root correspondence and fresh provider
issuance stay scoped admitted hypotheses with provenance, while downstream
conservation is derived.

That remainder is not assumed destroyed, reclaimed, reissuable, or kept by the
provider—those are separate provider-ledger states. If the closed algebra
cannot derive the remainder, partial-boundary admission rejects. In reports,
`retired` means only that measure left this checked frontier. A checked partial
exit composes the partition primitive's authored theorem with the exact
terminal call on the remainder; field names or constructor shapes never prove a
partition.

A qualified linear input crossing a native boundary keeps its exact argument
path, entry claim source, and completion receipt, and selection, target
settlement, object/image construction, and installation all replay that record.
Qualification neither alters the ABI carrier nor authorizes replacement claims.

## Independent and related measures

Independent measure-bearing qualifications on one value conserve separately.
When a relationship between two quantities carries authority, the conserved
measure itself must encode that relationship. Conserving virtual intervals and
physical pages separately would let children swap backing assignments, and a
contract accurately describing that swap would pass because guarantees are
checked against the body rather than the consumed parent. An `ensures` clause
alone is therefore insufficient.

A translation relationship lives in the coordinate space itself. Within one
virtual and one physical address space, a contiguous mapping from virtual
address `virtual_address` to physical address `virtual_address + Delta` is
represented as its virtual interval inside a space indexed by both address
spaces and `Delta`:

```omega
data Translated<Virtual, Physical, Delta: Int> { }

data Mapping<Virtual, Physical, Delta: Int> [linear] {
    virtual_base: u64;
    length: u64;
}

machine Installed::measure<Virtual, Physical, Delta: Int>(
    mapping: @Mapping<Virtual, Physical, Delta>
) -> IntervalSet<Translated<Virtual, Physical, Delta>>
satisfies Measure<
    Mapping<Virtual, Physical, Delta>,
    IntervalSet<Translated<Virtual, Physical, Delta>>
>::project
{
    IntervalSet {
        start: embed(mapping.virtual_base) as Nat,
        end: (embed(mapping.virtual_base) + embed(mapping.length)) as Nat
    }
}
```

The names above are illustrative. An interval `interval` in that space represents
mapping every `virtual_address` in `interval` to `virtual_address + Delta`.
Splitting conserves `Installed::measure` within the parent's space, so both
children keep the parent's `Delta` and together represent the parent's exact
mapping. A child handed the other child's backing fails either way: if it keeps
the parent's `Delta`, the predicate tying physical base to virtual base fails;
if it switches to the new backing's `Delta`, it enters a different space and
`separate` rejects it regardless of its contract. The existing interval algebra
enforces the association without adding a new algebra or extra trust in the
mapping package. Both the indexed measure and the physical-base predicate are
required—an offset label untied to actual backing proves nothing.

`Delta` is the exact mathematical integer `embed(physical) - embed(virtual)`.
For 64-bit addresses it spans `-(2^64 - 1)` to `2^64 - 1`, which fits in no
64-bit signed integer, so it is proof-only data and never a wrapped machine
difference. Executable code that needs to store or compare an offset keeps an
ordinary representation (such as a sign plus a `u64` magnitude with one form of
zero) linked to the index by an equation. Virtual and physical range bounds
stay separate obligations.

The address-space identities belong to the coordinate space: equal virtual
intervals and offsets in two different address-space instances are distinct
measures and never interchangeable. A surrounding type that already fixes both
spaces need not repeat them as parameters, though their identity still enters
the conserved measure.

Virtual ranges and physical backing keep their own claims and conservation. A
multi-run mapping holds one claim per contiguous run, each in its own space, so
the description scales with the number of runs rather than pages. A collection
may hold runs with different offsets; merging two into one translation claim
requires proving a common offset plus the other compatibility conditions.
Rights, installation evidence, and release obligations stay ordinary linear
data and domains under [mapping and reclamation](memory.md#mapping-and-reclamation).
Splitting preserves the installed association; remapping changes it only
through that lifecycle.

This coordinate-space model covers translation only. Any other correspondence
requires a specified compact measure model with decidable containment,
restriction, equality, and separation, plus checked operations preserving its
association and custody. Owned decomposition of such a correspondence rejects
until that model is specified; enumerating individual pages is not an acceptable
substitute.

Algebra values and denominators are pure proof data, not authority. Matching
denominators allow arithmetic, not claim compatibility or transformations.
Combination obeys the declared contract and general conservation/custody rules
rather than a blanket same-root rule. A local budget relates to external
capacity only via separate admitted unit/backing correspondence, from which the
checker derives containment. Pools drawing from one hardware capacity must
split or lease from its shared provider-issued root; independently installed
local pools cannot each spend the same hardware bound.

Every measure-capable root has a canonical internal account even when source
code exposes no projection. Checked establishment charges an existing account
for the transfer or lease duration and never mints a new runtime root. Hardware
access also binds the qualified root and footprint to the same selected
provider's backing and correspondence evidence; matching projections or
denominators alone grant no hardware access.

## Installed introduction schemas

Program-local root introduction is reconstructed from an authorized
declaration, never admitted from a producer-authored aggregate. The
reconstructed schema binds:

- the exact domain-authorized requirement and parameter position;
- the qualification and owner-unique measure projection and algebra;
- the normalized finite capacity or constrained-family instance; and
- parent lineage where required, artifact scope, and lifecycle scope.

Projection, algebra, and capacity must match the qualification owner's
independent normalized definition. A result route, ordinary call, missing
lineage, unbounded capacity, or non-enumerable installation shape cannot stand
in for introduction.

Installation supplies selected satisfiers, exact slot occurrences and lineages,
finite cardinality, and epoch. Verification derives the aggregate for that
installed artifact instance as an ordered roster of occurrence, algebra,
per-occurrence expression, and derived cardinality—never inferring scalar
multiplication for interval or subject-dependent measures.

A closed cohort binds the complete target-required slot set and commits all
eligible members atomically for one lifecycle ledger and epoch. Its reporting
snapshot records that closure and cohort identity even when aggregate rows are
empty. Coexistence accounting requires exactly one snapshot per live era,
keeping occurrence and epoch attribution rather than mixing unlike algebras or
symbolic capacities.

A snapshot is accounting evidence, not lifecycle or minting authority. System
admission combines verified instance totals and charges peak coexistence. An
assembly-local parent cap never establishes a cross-epoch ceiling.

## Runtime establishment

Target declarations determine the required-slot closure; missing, duplicate,
extra, or cross-profile selections reject. That closure is descriptive
evidence, not authority. One non-clonable registry authority bound to the exact
installed-code occurrence creates the sole ledger for that installation scope,
and dropping a ledger never reissues it. Slot and owner identities follow the
target declaration directly instead of compiler-local restatements.

The ledger issues its cohort verifier once, with no public constructor.
Prebindings must draw from retained required roots; sealing all eligible
members is transactional for one ledger and epoch, returning every lease on
failure. Mutable prebinding counts and compact fingerprints cannot establish a
root.

The closed cohort becomes a non-clonable epoch runtime, not a vector of
reusable mint grants. An installed-entry subject binds the exact root, ABI and
semantic parameter positions, qualification, carrier, invocation, and runtime
place.

Establishment matches that subject to one dormant cohort member, requires the
exact scalar paths named by the portable expression, evaluates proof-natural
arithmetic, and commits the account only while the lifecycle lease stays
current. Failed evaluation or substitution returns the subject without removing
the member.

The account keeps the full installed occurrence and lease; its lineage ID is a
report key. Aggregate schemas never silently collapse into one shared parent
root.

## Claim-local classifications

Classify each claim row individually, not the whole operation:

| Role | Required evidence |
| --- | --- |
| Introduction | No parent; exact authorized installed/provider-issuance occurrence and receipt. |
| Identity forwarding | Consume one exact parent and produce that same claim occurrence. |
| Derived transformation | Parent claims plus a checked theorem relating their measure to the result. |
| Custody exit/consumption | Exact authorized sink for an input with no checked output. |
| Loan | Non-owning edge with exact parent claim, range, polarity, and lifetime. |

One event can carry multiple roles—for example, forwarding buffer backing,
introducing provider-originated measure, deriving a new resident relation, and
consuming a completion token. A single operation-wide label cannot replace
these independent rows.
