# Ownership and multiplicity

Multiplicity controls use of established values, independently of representation,
borrowing, qualification and dependent facts. It is a type property,
not a trait or a qualifier repeated on each use.

| Multiplicity | Source property | Permitted use |
| --- | --- | --- |
| Unrestricted | `[copy]` | Copy and discard. |
| Affine | Default owned data | Move at most once; discard through eligible cleanup. |
| Linear | `[linear]` | Transfer or consume exactly once. |

`[copy]` and `[linear]` are mutually exclusive. Structural records, active sum
payloads, and concrete generic substitutions retain every contained obligation.
A nominal container's declared multiplicity cannot erase linear debt in an active
payload. An inactive case creates no obligation for its absent payload.
Copyability requires compatible owned contents and cannot duplicate unique
cleanup responsibility.

Shared reference and borrowed-view fields may occur in `[copy]` data when
every field satisfies the ordinary copy rules. Copying the record duplicates
its shared loan carriers, not its referents; it preserves their exact backing,
qualification, provenance, and lifetime obligations. It grants neither a longer
lifetime nor additional cross-activation sharing permission. Exclusive
`@mutable` and `@write` fields do not qualify. A record still requires an explicit
`[copy]` declaration; copyable fields do not change the affine default.

Machine-valued fields and `some` packages follow these same multiplicity rules.
A mutable reference inside a package remains exclusive. Opening a package
creates no duplicate loan or cleanup authority; moves and permitted copies
retain the package witness association and exact borrowed places. See
[some package scope](some_packages.md#scope-escape-and-borrowing).

## Property declarations

Lowercase bracket properties attach to the data declaration or type parameter,
as in `data Box<T [copy]> [copy]`. They are distinct from domain qualifications
and generate no callable behavior. The compiler derives `sized`. Explicit `copy` and `linear` requests are
checked at the declaration; failure rejects rather than weakening the request.
Fields and locals do not redeclare the multiplicity of their type: every use of
`T` receives the property fixed by `T`'s declaration and concrete generic
application. A conformance, selected provider, or lowering cannot change it.

Opaque boundary properties require accepted provider evidence. Ordinary packages
cannot append structural properties to foreign types or grant themselves opaque
claims. Apart from specified derived judgments, omitted properties are not
inferred, and there is no negative property syntax. Colon bounds such as
`T: copy` and detached attribute-prefix forms do not declare these properties.
The data and type-parameter property list admits `copy` and `linear`.
Resource protocols follow [the operation and storage rules](../resources/suspension.md). Binding-local `[erased]` has its separate
[relevance contract](../proofs/contracts.md#explicit-erased-bindings).

## Establishment and erasure

Distinguish initialized storage bits, an established semantic value, and a live
ownership obligation. Implicit zero-filling establishes no linear obligation.
Explicit construction of an all-zero linear value is legal and owed when that
value meets its type's validity conditions. An explicit
[`..` literal](data_and_literals.md#explicit-field-omission) remains ordinary
checked construction: it cannot fabricate a resource, and any established linear
value carries its normal obligation. There is no universal zero-valued consumed
inhabitant and no requirement that linear values exclude zero.
[Default-domain gating](dependent_values.md#default-domains-and-zero-initialization)
separately controls when storage may be observed as a value.

Conditional ownership uses an ordinary sum such as `Empty | Live(Task<T>)`.
The live case owns the task obligation; empty storage is not a fabricated
consumed task. Establishing one value creates one obligation. Moves, calls,
returns, receives, and storage operations transfer it rather than create copies.

Logical facts may be reused and weakened where logic permits. Consumable
permission is an affine or linear Type carrier, even if it has no runtime bytes.
Zero size does not require an `[erased]` marker and does not remove ownership.
Explicitly erased Type witnesses likewise retain identity, multiplicity,
validity, and conservation. Resource-sensitive mathematics may describe a linear
object logic without making the language's logical facts consumable.
See [proof erasure](../proofs/contracts.md#identity-availability-and-erasure).

## Paths and control flow

The permission context tracks exact established places, multiplicity, access,
loans, lifetime, and provenance. It is not a weakenable proposition catalog,
even when both analyses share one control-flow/place traversal.

Every normal path accounts for each live linear obligation by transfer or an
authorized terminal disposition. At an actual reconvergence, predecessor paths
must agree on the live ownership frontier. Independently terminating outcome
cases need not choose the same disposition: success may consume an input while
failure returns it, provided each case satisfies its exact published contract.
A path cannot consume an obligation and also return it or silently omit it.

[Process exit](process_exit.md#abandonment-and-survivors) explicitly ends its
bound domain with abandonment, including outstanding linear obligations. It is
not an ordinary consumer or proof of release. No post-exit frontier merges into
a returning branch, and no successful disposition receipt is fabricated.
Cross-domain survivor guarantees still require their specified evidence;
domain-ending authority cannot waive them.

Partial moves retain unselected siblings and make ancestors unavailable for
whole-value use or disposal. Transparent child paths do not duplicate a nominal
root obligation. They cannot evade a selected nominal cleanup: an occurrence
with one cannot be partially moved, and only an authorized complete consuming
pattern takes it apart. Duplicate and overlapping moves reject. An owned extraction
must identify the unique moved element and retain its residual frontier;
unsupported runtime-indexed extraction cannot fall back to forgetting the root.

Source and result claims keep their provenance through calls, terminal transfers,
wrappers, and generic substitutions. A moved input returned in an outcome
remains that same obligation. Ambiguous opaque multi-resource output maps reject;
equal bytes or matching result types are not transfer evidence. Terminal
[claim paths and residuals](../terminal-psi/ownership.md) specify independent
reconstruction and publication.

## Local type annotations

A named local declares its type at the binding, including when its initializer
is another local, a suffixed literal or a machine with a known result. Write
`let name: T = value;` or `let mutable name: T = value;`. The initializer
is checked against that type. A local declared before initialization likewise
names its type. [Data-decomposition patterns](patterns.md#irrefutable-data-bindings)
bind fields according to the subject's declaration.

```omega
machine keep(x: i32 in Positive) -> i32 in Positive {
    let y: i32 in Positive = x;
    y
}
```

Here `x` already carries `Positive`. With a plain `i32` input the same
initializer fails, even if the checker can prove that `x > 0`. Establishing
membership requires an authorized route such as `x as +Positive` with its
premises proved. `let y = x;` fails for either input. Ordinary
[generic argument inference](generics.md#structural-type-equations-and-inference)
still applies inside the initializer.

## Owned local mutability

Under `immutable-binding-exclusive-loan` (owner ruling, 2026-11-12), modifying an established
ordinary local's owned storage requires a `mutable` binding. This covers direct
assignment, writes to owned fields or array elements, and formation of
`@mutable` or `@write` loans to those places. A callee cannot grant writable
access that the caller's place lacks. Initialization remains subject to the
ordinary establishment rules.

Binding mutability is not deep immutability. A non-`mutable` local holding an
existing `@mutable T` or `@write T` may use or reborrow that reference's
authorized referent without making its own carrier mutable. Replacing the
carrier and writing through it are distinct operations. The same distinction
applies when a reference is reached through a record field.

By-value use still follows multiplicity: copyable values may be copied,
affine values moved, and linear values transferred with their obligations.
A non-`mutable` binding does not prevent a permitted move; the recipient may
bind its own value mutably. Neither `mutable` nor a move overrides loans,
domain access, invariant restoration, or other retained restrictions.
Atomic and externally mutable storage retain their separately declared
operation and access rules; they do not authorize arbitrary ordinary writes.

Writable-loan admission and [fact validity](../terminal-psi/fact_validity.md#mutation-and-current-storage-facts)
are independent obligations. Rejecting an illegal loan cannot replace
accounting for the writes of a legal one.

### Migration acceptance

Retain `fail/constraints/computed_local_value_invalidated` as a rejection of
the writable loan from an immutable owned local. Independently require the
mutable-local counterpart to reject its false unchanged-result postcondition,
for both literal and computed initializers; a counterpart promising the
written result must pass. Cover immutable owned record fields, array elements,
and write-only lending, alongside permitted use of an existing mutable
reference in a non-`mutable` local. Audit fact shortcuts that infer stability of
reachable storage from binding syntax, including reference fields; writes
invalidate overlapping places while proved-disjoint siblings retain facts.
Migrate affected sources to `mutable` where they actually lend owned storage
for mutation, without changing what the programs do.

## Borrows and aliases

A reference type and a borrow expression both start with `@`. Each `@` adds
one layer: `@@T` is a reference to a reference, and `@@x` borrows a borrow.
The word `mutable` or `write` specifies the access granted by that layer.

| Source access | Authority |
| --- | --- |
| `@T` | Shared observation under its loan contract. |
| `@mutable T` | Exclusive observation and mutation. |
| `@write T` | Exclusive mutation without observation of existing content. |

These are ordinary loan modes, not exemptions from
[domain-owned access policy](domains.md#domain-owned-read-and-write-authority).
Reader and writer lists restrict observation and mutation of the exact
qualified subject, including a qualified field reached through an owned parent.
A restricted reference may be forwarded to an authorized machine; merely owning
or borrowing it does not activate that machine's grant. Authorized calls may
delegate bounded access to helpers through existing argument and reborrow rules.
The permission context retains that authorization separately from multiplicity,
loan polarity, and predicate facts. Returning or casting a reference cannot
silently make an invocation-scoped grant permanent.

Loans retain their own compatibility rules; they are not all exact-once linear
values. Shared loans may duplicate or reborrow, while exclusive loans must not
overlap incompatibly. A by-value reference transfers or copies its loan carrier,
not ownership of its referent. Borrowed arguments continue to denote the original
storage, not a caller-side snapshot chosen because the referent is small.

`@write T` requires an existing valid `T`, not vacant construction storage.
Explicit attenuation from mutable access cannot be reversed into readable access.
Exclusivity prevents reading old contents through a second alias. Metadata,
written inputs, and supplied proof facts may support a write; loading the referent
may not. Displaced custody and invariant-window obligations still apply.
[Structural access](../terminal-psi/structural_access.md) owns the full operation
and opaque-provider non-observation contract.

Reborrowing retains exact immediate parent lineage. Shared children freeze the
parent's mutation; exclusive children suspend the corresponding parent branch.
Restoration needs the complete child/cohort closure, not merely expiration of
a convenient alias name. A loan held by a local closes after the last use of
that local and of every loan derived from it, not at the end of the enclosing
block:

```omega
let first: @mutable u8 = @mutable items[0];
$first = 0;
items[0] = 1;        // accepted: `first` is not used again
```
 Access attenuation does not change the parent's original
authority. [Loan compatibility](../terminal-psi/loans.md) owns captured places,
formation proofs, lifetimes, closure order, and restored-use evidence.

[Source lifetimes](lifetimes.md) specify explicit binders, result elision, and
structural carried-loan transport through values and terminal transfers.

Suspension does not end a loan, restore its parent's access or transfer ownership
of its referent. Borrowed arguments and other retained loans remain valid for the
whole incomplete call, including parked intervals, under
[loan and backing preservation](../resources/suspension.md#borrows-across-suspension).
Return, cancellation and replacement may release them only through their ordinary
checked closure/disposition paths. A final call in a transition arm supplies no
exception and does not allow reclaiming backing still needed by its callee.

## Borrowed-storage invariant windows

An owned move out of a place reached through `@mutable` may temporarily leave that
place unestablished. This is an ownership invariant window, not permanent
ownership of the borrowed referent or a new source mode. The move transfers the
removed value's exact custody to its destination and records a restoration
obligation on the original place and loan. The remaining storage does not own a
second copy. Zero-filled or stale bytes do not fill the hole.

While the window is open, the absent subtree cannot be read, borrowed as a value,
moved again, or disposed. Ancestors are unavailable for whole-value observation,
calls, transfer, and cleanup. Disjoint established siblings remain usable under
ordinary loan and dependent-fact rules. Existing restrictions on partial moves,
including nominal whole-value cleanup, still apply; `@write` does not gain
permission to extract old content.

Assignment of a valid owned replacement to the exact vacant place closes the
ownership window. The replacement need not be the removed value, but both values'
obligations must be accounted for. There is no old field value to dispose at that
store. Required type, domain, contained-loan, and parent-coupling obligations must
also be restored before an observation relying on them. Predicate evidence alone
cannot establish absent content. [Carried-loan transport](lifetimes.md#carried-loan-transport)
tracks loans in the removed and replacement values independently.

Every return or terminal transfer from the region owing restoration, scope
expiration releasing its custody, or restoration of the borrow to its parent
must close the window. Calls on the detached value or disjoint storage follow
the [boundary call rule below](#boundary-calls-during-restoration) and the
ordinary [invariant-window fences](dependent_values.md#invariant-windows).
At reconvergence, predecessors must agree on the exact live ownership and open
restoration obligations; one repaired branch does not repair another.

Suspension must retain the exclusive loan, exact hole, removed-value custody,
and restoration obligation without exposing the incomplete owner. Its resume
and cancellation paths must satisfy their ordinary loan and cleanup contracts;
otherwise suspension with the window open rejects. Recoverable failure does not
cancel restoration debt. Crash and process exit follow their existing abandonment
and survivor contracts, not an invented cleanup successor or rollback; abandoning
a window supplies no survivor-safety theorem.

This adds no placeholder value, runtime liveness flag, or special exchange-only
syntax. Diagnostics identify the opening move and the path or observation that
requires restoration. [Terminal ownership](../terminal-psi/ownership.md#borrowed-storage-restoration)
must independently reconstruct the window rather than trust producer approval.

### Boundary calls during restoration

A boundary call may consume a value moved out of mutably borrowed storage.
Check the requirement's admitted contract and the arguments at this call
site. Together they must establish that the call cannot observe or expose
the incomplete owner, and that every path that hands the storage back first
restores it. Unknown access or outcomes require refusal. The decision must
hold for every implementation allowed by the requirement.

For example, in `conn.session = Tls::advance(conn.session);`, moving the
owned session leaves a hole until the assignment stores the returned value.
Admit the call when it can access only the detached session and its outcomes
permit restoration. Reject it if a carried reference, callback or provider
authority could expose the incomplete connection. `reaches none` alone
bounds service reach and leaves those access questions open.

`blocks?` / `blocks` alone permits waiting on the worker while the caller retains
exclusive custody. It does not require closing the window. Suspension,
cancellation, recoverable failure and abandonment retain the rules above.

## Consumers and cleanup

Ownership is determined by each ordinary parameter's type: `value: T` receives
an owned value; `value: @T` and `value: @mutable T` receive references. A qualified
machine name adds no hidden argument or ownership category. All calls preserve
the parameter's ordinary transfer, loan, cleanup and disposition obligations.
For example, `Resource::close(move resource)` transfers to a consuming
`resource: Resource` parameter; `Resource::inspect(@resource)` does not.
There is no terminal-consumer annotation and no inference from the machine's name.

A call returning an outcome containing the obligation transfers it back. A
normal return without it requires its authorized disposition within the
callee. Pending or failure outcomes of incomplete consuming operations retain
the live input rather than discard it. A call with a borrowed argument cannot
silently become an owned consumer.

Affine ownership permits eligible automatic cleanup. Linear ownership permits
it only when the type owner declares that exact plan as a valid terminal
disposition. The hook must return normally and be infallible, nonblocking,
non-suspending, free of abnormal outcomes, and require no runtime authority
beyond its explicit value parameter. Termination alone is insufficient: the
transitive hook contract must exclude process exit as well as crashes. At the
death edge the compiler transfers ownership of the value to the selected
machine's ordinary `value: T` parameter, as a consuming call does.
[Nominal cleanup](../terminal-psi/ownership.md#nominal-cleanup) owns the selected
cleanup edge and ordinary consuming early-disposal call.

The data declaration's owning package authorizes its nominal cleanup through
[`dropped by`](domains.md#domain-selected-automatic-cleanup) on the default or a
named domain. Inheritance and conjunction permit zero or one distinct resolved
machine application: identical selections coalesce and differing selections
conflict, without overrides or sequencing. Its selected cleanup operation is
an independent static machine with exactly one parameter, the subject, taken by
value as `value: T`. It is not a data-owned method. The exact
owner/type/disposition identity, not a receiver flag or `T::drop` name lookup,
selects the compiler cleanup edge. The legacy `machine T::drop` attachment is
retired under `no-data-code-attachment`. An unrelated ordinary machine named
`drop` has no reserved meaning.

Named decision: `owned-cleanup-consumer`, settled 2026-11-10. Cleanup ends the
value, so the selected machine owns it. A value with a selected cleanup is an
ordinary owned `T` through every move and call. It ends at one explicit place:
a complete consuming pattern, which takes the wrapper apart into its owned
components.

```omega
data Lease [linear] dropped by end_lease {
    pool: PoolHandle;
    slot: SlotClaim;
}

machine end_lease(value: Lease) {
    let Lease { pool, slot } = move value;
    PoolHandle::give_back(move pool, move slot);
}

public machine into_parts(value: Lease) -> LeaseParts {
    let Lease { pool, slot } = move value;
    LeaseParts { pool: move pool, slot: move slot }
}
```

The names are illustrative. `end_lease` is the selected cleanup; `give_back`
takes both components by value, which a machine holding only a reference to the
lease could not supply. `into_parts` is declared in the package that declares
`Lease` and hands the components to its caller without the cleanup running.

**Who may write the pattern.** A complete consuming pattern on an owned
occurrence with a selected cleanup is accepted only when the enclosing machine
is declared in the carrier's owning package, or is the exact cleanup machine
application selected for that occurrence. Anywhere else it rejects, whether or
not the fields are visible. Authority comes from where the machine is declared,
not from where it is called, instantiated or inlined, so a generic helper from
another package gains nothing by being applied to the type. A selected machine
declared in another package holds the permission for itself only, not for that
package or its helpers. Other packages use the consuming operations the owner
makes public.

**What the permission is.** It is permission to end the nominal wrapper and
nothing else. It grants no read, write, take, establishment, loan or resource
authority, and every access policy, qualification and backing rule on the
components applies as usual. Owning a wrapper around another package's
protected resource does not permit dismantling that resource.

**What the pattern does.** It consumes the complete value and partitions its
active structure under ordinary ownership rules. The nominal cleanup obligation
of the wrapper is satisfied there, and no `T` remains to be cleaned up.
Components bound by the pattern are ordinary owned values. Components ignored
with `_` or `..` keep their disposal obligations and are disposed of by their
own cleanup. Every obligation carried independently of the wrapper, such as a
capacity claim, provider completion or backing custody on the whole
occurrence, must be transferred to a resulting owner or legally settled; the
pattern cannot make it disappear. A projected move such as `move value.field`
does not start this transition and still rejects.

**Before the pattern.** The value keeps its ordinary type and cleanup. An
intact value that reaches a death edge invokes its selected cleanup, including
inside the selected machine. That generated invocation is an ordinary call for
[termination](termination.md#calls-and-productive-loops), effect, reach and
stack analysis, so a cleanup machine that lets its subject die whole cannot
establish its own completion and rejects.

**The selected machine.** It is an ordinary static machine with a unit result.
Source may call it with an owned argument, which disposes of that argument
exactly as its death edge would. The eligibility restrictions above are
unchanged and cover the whole machine, including every operation it calls and
every remaining component's disposal. An explicit consumer such as
`into_parts` is not bound by them and has its ordinary contract.

**In place.** The transfer and the partition are of ownership, not of bytes.
A subject whose storage must retain its address under an outstanding loan stays in its storage through the
transfer, the pattern, the use of its components and their disposal, and that
storage is retired only when nothing depends on it. Returning a component is
legal only when the result preserves the backing and address stability that
component needs.

Every owned death edge derives an internal contextual cleanup row: Type-side
disposition eligibility, proposition prerequisites, operational effects/reach/
work, and derived guarantees remain separate. Prerequisites must be proved
locally or already authored in `requires`; neither public nor private body
analysis may invent a new caller demand. Generic rows remain symbolic until
substitution supplies the exact structural plans and contracts. Containers need
no nominal `Disposable` bound, and an instantiation lacking legal element
disposition rejects. Diagnostics identify the authored hook clause and edge,
not an internal synthesized predicate.

Cleanup promises only its owner's disposition, not durable output or protocol
completion. Fallible/coordinating work uses explicit `flush`, `close`, `commit`,
`finish`, or cancellation/settlement operations and their ordinary result
contracts. Source `suspends`/`suspends?` and `blocks`/`blocks?` acknowledgements
apply when needed but do not discharge custody. A task without automatic
disposition must be finished or transferred; `request_cancel` retains its claim. Scope exit cannot implicitly
wait, detach, or lose a bound task. Strict use of returned results alone does
not enforce that lifecycle.

Automatic abandonment requires a contract declaring implicit disposal harmless.
A claim whose loss permanently withholds external capacity remains linear with
an explicit terminal choice: release, or an authorized abandonment recording
the loss. Deployment policy may forbid abandonment independently of memory
safety. Enqueuing deferred reclamation transfers the obligation rather than
discharging it; the queue needs capacity, servicing, progress and resource
contracts covering eventual discharge.

## Construction and disposal order

Assignment follows the [destination-first schedule](expressions.md#evaluation-schedule):
capture the destination, evaluate the replacement, then replace there under the
ordinary ownership rules. Any displaced-value cleanup and installation name
that same captured place, even when the right-hand side changes its selector.
Capturing does not itself dispose of or move the old value, and does not waive
the loans or backing-lifetime obligations that keep the destination valid.

Independent roots clean up in reverse declaration order, so later locals precede
earlier by-value parameters. The selected nominal cleanup runs first and the
fields it leaves are then disposed of structurally; only the active sum payload
is present. Borrow and ownership
dependencies must fit this order: an owner cannot die before cleanup depending
on its borrow. A different release protocol requires an explicit owner or
consumer, not reconstruction of dynamic acquisition history.

Named record/case literals establish fields once in authored expression order.
Abandoning partial construction disposes the established prefix in reverse
establishment order; partial call-argument staging follows the same rule.
After successful construction, aggregate cleanup instead follows recursive
reverse declaration order. Canonical field identity and physical layout do not
reorder evaluation or partial-construction cleanup.

[Runtime-count owned runs](../resources/typed_runs.md) retain established elements
and their obligations in an erased ordered-cell custody summary. An explicit
consuming traversal can discharge cells one at a time while preserving the
remaining run; it needs no runtime ownership bitmap. A mutable element borrow
uses the same restoration windows as other borrowed storage. Removing a cell
repairs the dense occupied range or replaces the value before releasing the loan;
permanent holes require an explicit optional-element representation.

Literal fixed arrays establish elements in increasing index order and clean
the statically known live residual set in decreasing order, recursively and
excluding moved elements. Authored moves retain authored order. No runtime
liveness bitmap or data-dependent cleanup loop replaces this static schedule.
Each normal edge retains its own exact transfers and cleanup; a crash has no
cleanup successor. [Calls and outcomes](../terminal-psi/calls_and_outcomes.md)
separately governs successful completion and budget suspension without replaying
an already committed transfer.

## Content and ownership

Whole-claim conservation does not require dependent types or imply divisibility.
Only an exact qualification's owner-unique `Content<Owner, A>` projection adds
[content conservation](../resources/content_custody.md). Its n-ary theorem is
additional to accounting for each whole claim; per-child containment or equal
scalar totals cannot rule out overlapping children. Retired content means
leaving checked custody, not necessarily destruction or reclamation.

Borrowed subranges and access views may retain one owned root without splitting
its content. Independently owned children require conservation. Merging cannot
restore discarded permissions; authority that must return is a separate loan
or claim. A counted pool of `n` units is not a protocol requiring delivery to
`n` distinct destinations.

Copyability alone grants no concurrent sharing permission. Erasure and
qualification forgetting preserve outstanding loans and claims.
Multiplicity may leave executable representation only after complete ownership
and cleanup checking; artifacts retain the required conservation evidence.
Every published permission event needs exact realization or a checked no-code
reason. Missing or invalid realization cannot publish a partial permission ledger.
