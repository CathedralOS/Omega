# Value-dependent facts and views

Range predicates, contracts, and layout/view conditions can refer to in-scope
program values. These are flow-sensitive facts about exact values and places,
not runtime computation of nominal types. This systems contract does not limit
general mathematical quantification in the
[selected foundation](../proofs/foundation.md), which uses its
[mathematical source binders](../proofs/mathematical_bindings.md) and
[native inductive profile](../proofs/inductive_profile.md).

## Static indices and runtime witnesses

| Dependency | Representation and checking |
| --- | --- |
| Const index | Canonical static value or licensed symbolic expression participating in static application identity. |
| Runtime-capable generic index | Exact value subject bound by a non-const value binder; its runtime content is not a static specialization key. |
| Stored witness | Ordinary field or parameter whose value constrains another field or region. |
| View witness | Ordinary value such as count or stride fixed when a borrowed view is established. |
| Flow fact | Erased proposition valid for its exact subjects at the current program point. |

Runtime values never become const-generic arguments; instead, they supply
runtime-capable value binders under
[generic staging](generics.md#value-binders-and-const-requirements). Static
eligibility and canonical encoding follow
[semantic evaluation](evaluation.md#canonical-static-identities), whereas
runtime-index compatibility tracks exact subjects and checked relationships.
Type relevance and erased witness identity or multiplicity follow
[proof erasure](../proofs/contracts.md#identity-availability-and-erasure), not a
blanket ban on proof-only values.

A slice's length and a sum arm's active payload facts are ordinary examples of
value dependence. A runtime descriptor view may track `count` and `stride`:
access must prove the actual spanned range fits inside its backing extent
instead of assuming the foreign stride matches a compiled record size. Row-major
access similarly relies on the relation among dimensions, coordinates, and total
extent. Boundary output parameters can serve as stored witnesses through exact
postconditions.

Dynamically sized regions live behind checked views or provisioned storage.
Runtime witnesses imply no variable-sized stack locals, implicit boxing, or
hidden global layout descriptors. A runtime-sized region inside an activation
uses an explicit bounded extent claim under
[runtime-sized activation storage](../resources/activation_storage.md).
[Layout plans](../layouts/plans.md) and [recasts](../layouts/recasts.md) govern
representation and view legality. Naming a runtime value in a fact never wraps
it in a proof tuple or allocates a hidden witness.

`Buffer<count>` can track a runtime extent when Buffer declares a
runtime-capable value binder and has a valid storage realization. It does not
allocate count elements, monomorphize per-count code, or authorize runtime-sized
inline stack storage—that still requires a bounded claim under
[runtime-sized activation storage](../resources/activation_storage.md), even for
activation-local buffers. A `const` binder still demands static knowledge.
Existing const-indexed domain families keep their declared binding time;
runtime-capable indices neither reinterpret them nor turn runtime data into
nominal types.

## Establishment and witness loans

A value dependency must be proved statically, established by a visible guard or
contracted decoder/validator, or rejected. `as` follows
[domain casts](domains.md#domain-casts). The compiler never inserts runtime
checks to rescue an unproved refinement. An explicit runtime check owns its
false branch, and a decoder establishes only the predicates it actually checks,
never firmware truth or routed authority.

Borrowing a dependent place read-loans every witness its validity depends on, so
those witnesses cannot mutate while the borrow lives. Facts and loans are
checked together before erasure; dropping a layout parameter or displayed
qualification never lifts that loan.

Across calls, facts cross only through exact parameter/result substitution and
checked contracts. Machine-arrival requirements are proved on every incoming
edge and assumed on arrival. Writes invalidate stale entry facts; a loop
backedge cannot prove itself from a premise broken by its own writes. See
[invocation contracts](state_contracts.md).

## Default domains and zero initialization

A data declaration's field qualifications and `requires` clauses define its
default domain; omitting `requires` adds no constraints beyond ordinary field
and type rules. An optional data-level `dropped by` clause selects the default
domain's
[automatic cleanup selection](domains.md#domain-selected-automatic-cleanup)
independently of validity predicates. Omitting predicates does not make a domain
uninhabited. Zero-initializability guarantees a storage representation, not
universal validity or ambient write authority; zeroed storage can be used as an
established value only once its default-domain obligations hold.

Field qualifications may also carry
[domain-owned read/write restrictions](domains.md#domain-owned-read-and-write-authority).
Proving validity never grants access forbidden by that policy. The policy stays
attached to the governed field across parent borrows, projections, whole-place
writes, and domain removal. Invariant windows allow temporary invalidity only
under already-authorized access and never waive reader or writer restrictions.
Fresh construction and policy installation follow domain establishment rules,
not file-local or constructor privilege.

Write constraints over fields and active-case payloads in data `requires`, where
`self` refers to the whole value as in named domains. Payload projections need a
prior case guard; case declarations accept no `requires`. See
[case-dependent default domains](data_and_literals.md#case-constraints).
Bracketed scalar range suffixes are not an alternate default-domain syntax.

Boundary provider slots are not data fields and add no default-domain
obligation. Provider planning resolves every demanded exact requirement before
realization; that separate check neither alters containing-data validity nor
grants authority or storage.

[Case-dependent default predicates](data_and_literals.md#case-constraints) can
tie the active case to type parameters and payload values while staying
conjunctive with that case's payload validity. Zero representation always picks
the first declared case, even if its constraints fail for a specialization; the
compiler never searches for a first satisfiable case.

When zero satisfies the default domain, the type is zero-constructible;
otherwise it is gated, so construction or checked qualification must establish
its domain before observation. A literal without `..` initializes every runtime
field. With [explicit omission](data_and_literals.md#explicit-field-omission):

- An immediately consumed or immutable literal must supply every field whose
  zero value breaks its obligations and prove the complete coupling.
- A `let mutable` local or mutable place initialized with `..` zero-initializes
  fields that have a zero representation (opening an invariant window where zero
  violates `requires`) and leaves non-zeroable omitted fields as uninitialized
  ownership holes until later writes close them before observation.

Zero-initializable storage never allows omitting fields without `..`.
Establishment is monotone as observed: `let mutable` omission or mutation may
temporarily open an invariant window, but no consumer ever sees a value outside
its required domain.

Generic bodies prove establishment from their declared contracts and flow facts.
They may rely on proved zero-validity, but cannot depend on a later
specialization to justify an unchecked observation. Zeroing raw storage is
always separate from establishing a value: for `Value<T>` in the case-constraint
example, `T == i32` establishes the all-zero Integer value, whereas an
unconstrained `T` does not and `Value<bool>` stays gated until validly
constructed.

Allowing [uninhabited domain declarations](domains.md#uninhabited-domains) never
weakens this gate: allocating or zeroing storage never establishes an impossible
qualification.

Gating propagates outward through containment; a zero-valid first sum case can
represent emptiness without constructing a gated payload. Machine-owned storage
may start zeroed while gated fields stay inaccessible until established. Storage
validity does not automatically prove partially initialized runtime-indexed
arrays, which need exact element and extent evidence. Propositions and
proof-only values with no runtime bytes incur neither ZII nor layout
obligations.

<a id="mutable-receivers-and-declared-field-domains"></a>
### Mutable arguments and declared field domains

An ordinary `value: @mutable T` parameter carries `T`'s declared field and
default-domain obligations at call, entry, and return. The caller establishes
them, the callee assumes them on entry, and the callee restores them before
returning under ordinary invariant-window rules. Whether zero satisfies those
domains is irrelevant once an established value is passed in.

Contracts may add `requires value in Domain` and matching `ensures`. An extra
input domain need not survive a call unless the contract promises it. Zeroed or
partially established storage still needs establishment before a readable
borrow; a qualified machine name grants no validity exception.

This predicate rule never drops a governed subject's access policy. Removing a
displayed domain or invalidating a flow fact creates no read or write grant;
installed restrictions stay in force for their governed lifetime.

#### Lent storage retains its declared domains

Named clarification: `lender-domain-restoration`, ratified 2026-11-03.

A local declared `value: T in D` owes restoration of `D` just like a field
declared with that qualification. Lending it does not convert that debt into an
expiring input fact. Any mutable loan—even a view whose displayed type drops `D`
via a [cast on the reference](domains.md#mutable-views)—keeps the storage's
original obligations. Writes may open an invariant window, but the owner's
required predicates must hold again before the qualified storage is observed as
valid or handed back. A borrower's internal calls and terminal transfers check
their target contracts while carrying that restoration obligation forward; they
do not count as handback to the owner. A call can neither silently change a
local's declared type nor make invalid storage usable under its old type.

An extra input qualification instead describes a fact passed for one call. If
the underlying storage does not declare that domain, the fact may expire unless
the contract promises it afterward. Thus an entry-qualified helper can accept an
unqualified lender yet be rejected for a lender whose declared domain its
post-state does not restore. Call and handback checking must track that
difference; the parameter's spelling alone cannot tell what the owner owes.

For example, a library `Ascii` domain on a byte array excluding 255 must be
restored when a local declared `in Ascii` is lent and returned; no encoding name
is compiler-known. A predicate-free domain owes no predicate proof, yet its
establishment provenance, access policy, and custody still apply. An
unrestricted empty tag promises no hidden invariant; protocols needing
restricted witnesses or writes must declare routes and access policies, which no
cast can bypass.

### Contract-based repair

Ratified 2026-11-05: ordinary `requires` and `ensures` compose repairs of a
lender's named qualification, with no new repair syntax. A receiving machine
must satisfy its own parameter, default-domain, and entry requirements from the
current contents. It may accept a weaker view while the owner's stronger domain
remains owed, as long as exclusive custody and the restoration debt stay tied to
that storage until handback. The caller forms that weaker view with a
[cast on the mutable reference](domains.md#mutable-views), which may drop any
domain the lender could re-add itself when the loan ends. The cast never cancels
the debt: each removed domain must be re-established under its own `+D` rules
for the resulting contents.

A helper's checked normal-completion guarantees can discharge the caller's
restoration promise. At a terminal call, prove the successor's entry
requirements first and compose its guarantees into the enclosing completion
contract; a future guarantee is never available at transfer entry. Missing
restoration evidence rejects completion or handback—extra helper layers or
recursive cycles cannot turn an unproved promise into proof. Recoverable
outcomes must satisfy the obligations of their handback; cleanup, suspension,
and crash keep their own contracts.

None of this relaxes a data type's default domain. A callee taking
`@mutable Tree` still requires `Tree`'s default domain on entry even if it
ensures that domain on exit. Unestablished wholes, missing fields, and invalid
references cannot pass as valid values; multi-step repair must keep each
intermediate view valid under its weaker declared type.

When an overlapping write invalidates predicate-only membership, fresh proof of
the domain's defining predicates for the current subject re-establishes it,
using ordinary checked guarantees and theorems. The named predicate and its
defining clauses follow the same admission path before and after mutation.
Establishment routes, provenance, access, and cleanup stay separate—unfolding a
predicate never creates them. Unaffected facts survive outside the mutation
frame; invalidated facts need fresh evidence.

### Collection invariants

For `per-element-array-bounds`, write an ordinary pure, total, terminating
machine over the collection and call it in `requires`. Its body walks elements
using ordinary recursive machines; Omega adds no `forall`, `foreach`, or
bracketed scalar-range suffix.

For example, a field `cells: [i32; 16]` can carry
`requires cells_valid(@cells) == true;`, where
`cells_valid(cells: @[i32; 16]) -> bool` returns true iff every element is 0 or
1. Calling it in a proposition must satisfy
[semantic evaluation](evaluation.md) admission. This states its mathematical
meaning, not an automatic runtime scan on every write.

Construction proves the collection predicate; writes must preserve or restore it
under ordinary invariant-window rules. A checked helper theorem can derive that
an indexed element is 0 or 1 from the predicate and a valid index. Simply naming
a predicate never hands the checker elementwise facts automatically—those come
from checked reasoning about the machine, not a new quantifier or unchecked
decomposition rule.

## Invariant windows

An invariant window is compiler-tracked proof debt—not a `relax` keyword,
runtime poison flag, or mutable validity bit.
[Exclusive storage recasts](../layouts/recasts.md#deferred-establishment-on-exclusive-storage-casts),
uninitialized locals, and `let mutable` bindings with
[`..` omission](data_and_literals.md#explicit-field-omission) may open initial
establishment debt before a valid value exists. Geometry, authority, and custody
must hold immediately; casting storage to a target type does not make its bytes
a valid value. Field writes and checked evidence must establish the whole value
before ordinary typed use. Only the cast's pending-view formation is permitted,
not arbitrary later borrows, calls, or publication. Source handback and cleanup
of partially initialized resources remain separate obligations.
[Borrowed-storage ownership windows](ownership.md#borrowed-storage-invariant-windows)
enforce the same discipline for moved-out values: moving out opens restoration
debt, and storing an established value closes it. Unlike present bytes whose
domain is temporarily unproved, an ownership hole has no value to reason about.
Ownership restoration and domain restoration are independent—closing one never
discharges the other. Ownership rules govern calls on detached values and
disjoint siblings without weakening the domain fences below.

A write proved to preserve the default domain leaves it established. Otherwise
the write opens a window on the place while keeping its new contents visible to
flow reasoning. The domain must be proved again at the next consumption point:

- Any read relying on the domain or a dependent coupling.
- Any borrow creation or call consuming the affected domain.
- Any transfer, return, scope exit, or loan handback that releases custody or
  supplies the value under that domain (contract-based repair of a lender's
  named qualification follows the delegation rule above).
- Any boundary or capability-carrying call that may observe or expose the
  affected storage, even through authority not passed as an argument.

A call may skip closing an unrelated domain window only when its complete
access, effect, and outcome contracts prove it cannot observe or expose the
broken coupling, disturb its witnesses or restoration, or release the custody
blocking observers—counting argument evaluation, callbacks, and capability
state. An empty mutation frame alone proves neither absence of reads nor
non-exposure, and unknown access or effects are treated conservatively. This
exception grants no new borrow authority, makes no unfinished value valid, and
leaves initial-establishment and ownership-hole rules intact. Boundary calls on
detached owned values follow the
[borrowed-storage restoration rule](ownership.md#boundary-calls-during-restoration).

An unclosed window rejects with both the opening write or cast and the failing
consumption site. Borrow exclusivity stops other observers from seeing the
window, and dependent loans pin their witnesses so conflicting writes cannot
open one. Write-only access must restore validity from written values,
structure, and supplied facts without reading its referent.

Recoverable failure never cancels a window: once established, a value cannot be
discarded while its cleanup or obligations rely on a broken invariant. Failed
initial establishment creates no value, leaving raw storage under its existing
claim. A crash may abandon an open window without giving a survivor-safety
theorem; [crash semantics](../terminal-psi/calls_and_outcomes.md#crash) governs
that outcome.

## Mutation frames

Named decision: `published-write-frames`, settled 2026-11-10.
A call's frame is the existing storage it may write. A caller's fact about
current storage survives the call whenever its storage dependencies are provably
disjoint from that frame, accounting for aliases. For a checked body, the
compiler infers the frame and publishes it as part of the machine's contract:

```omega
public machine set_time(entry: @mutable Entry, time: u64) {
    entry.at = time;
}
// published frame: entry.at

set_time(@mutable e, 5);
use(e.owner);        // facts about e.owner survive
```

Frames have no source syntax. A wider frame invalidates only facts about current
storage it might write: earlier snapshots stay valid, and callee postconditions
still establish facts on return. A frame proves nothing about stored contents
and grants no authority.

**Where a frame comes from.**

| Callee | Frame |
| --- | --- |
| A checked body, public or private | Inferred from the body and published. |
| A static requirement or callable parameter | The selected machine's published frame, by substitution. |
| A runtime callable value, a boundary or foreign operation | The ceiling: all existing storage the callee is admitted to write. |

Because a body can write only what its signature and authority permit, an
inferred frame never exceeds the ceiling—the same rule that lets
[reach](effects.md#static-binder-contract-dependencies) infer from a body.
Callers inside the same fingerprinted verification unit may use the body's exact
summary; all other callers use the published frame.

**Identity.** The inferred frame belongs to the published contract and interface
identity, just like an inferred reach row. Editing a body in a way that widens
its frame is an interface change even when its header is unchanged, forcing
dependents to revalidate. Narrowing the frame is compatible.

**What a frame lists.** A published frame is a set of static paths, each a
parameter followed by zero or more field selections. Indexed writes name the
whole indexed place, and sum writes name the whole sum. Each path covers the
named place and any backing it owns via custody evidence, following references
just as the parameter does. The compiler identifies that footprint at entry and
tracks it across moves; moving pre-existing storage into a place does not fold
that storage under the place's path.

**Every access path counts.** A frame includes writes to existing storage
through every admitted route: mutable and write-only borrows, owned backing,
reference fields, atomic or synchronized access through shared references, and
capability-held authority. It counts writes during argument and index
evaluation, delegated calls, and callbacks. Writing and restoring the old value
still counts as a write. A callee with unknown storage effects contributes its
full ceiling, never an empty set, and a proved empty frame stays distinct from
an unknown one. [Service reach](effects.md) is an independent axis that neither
bounds nor exempts storage writes.

**Fresh storage.** Writes to fresh private storage stay outside every frame:
locals, scratch storage, and newly allocated backing initialized before being
installed or returned. Exposure obeys ordinary aliasing and access rules, while
allocator state keeps its own accounting.

**Wrappers.** A generic machine's frame is a term over its static callbacks: its
own fixed paths plus each callback's frame applied to its call-site argument
places. That term publishes as a row of
[static binder contract dependencies](effects.md#static-binder-contract-dependencies),
and each specialization substitutes the chosen callback's published frame:

```omega
public data UpdateEntry = machine(entry: @mutable Entry, time: u64);

public machine apply<const F: UpdateEntry>(entry: @mutable Entry, time: u64) {
    F(entry, time);
}

apply::<set_time>(@mutable e, 5);   // this application's frame is e.at
```

**Opaque calls.** Runtime callable values and boundary operations have no body
to infer from and no static selection to defer to, so their frame is the
ceiling. Two tools limit what callers lose. First, borrow only the subplace
(`@mutable entry.at`) to shrink the ceiling itself. Second, state preservation
in the requirement (`ensures entry.owner == old(entry.owner)`), which restores
value facts on return under
[restored values](state_contracts.md#restoring-a-saved-scalar-value) while still
allowing intermediate writes. Through a reference, bare field reads describe
exit contents and `old(...)` describes entry contents; this never makes a
by-value parameter's contract name refer to its final local working value (see
[contract inputs](state_contracts.md#contract-inputs-and-working-values)).

Writes invalidate flow refinements atom by atom on overlapping places; exact
postconditions may restore them or preserve untouched paths. Default domains and
explicit qualifications must be re-proved before use rather than assumed intact.

Frames carry exact subject substitution across aliases, calls, and terminal
transitions. Where only collection-level origin is known, later field
projections cannot regain finer precision without fresh evidence. Any
unrepresentable origin or incomplete recursive summary falls back to the
conservative ownership ceiling, never an empty write set. Frame inference grants
no borrow authority and cannot preserve facts across unmodeled external writes.
Implementation analysis limits belong beside the lowered-form checker, not in
the language's dependent-value specification.
