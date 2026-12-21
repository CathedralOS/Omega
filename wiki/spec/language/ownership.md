# Ownership and multiplicity

Multiplicity controls how code uses an established value, independently of
layout, borrowing, domain qualification, or dependent facts. It is a property
of the type, not a trait or a per-use qualifier.

| Multiplicity | Source property | Permitted use |
| --- | --- | --- |
| Unrestricted | `[copy]` | Copy and discard. |
| Affine | Default owned data | Move at most once; discard through eligible cleanup. |
| Linear | `[linear]` | Transfer or consume exactly once. |

`[copy]` and `[linear]` are mutually exclusive. Structural records, active sum
payloads, and concrete generic instantiations keep every obligation they
contain: a container's declared multiplicity never erases linear debt inside an
active payload, while an inactive case carries no obligation for its absent
payload. Copyability requires copyable owned contents and cannot duplicate
unique cleanup responsibility.

Shared references and borrowed-view fields may appear in `[copy]` data when
every field meets ordinary copy rules. Copying the record duplicates its shared
loan carriers, not its referents, keeping their exact backing, qualification,
provenance, and lifetime obligations. It extends no lifetime and grants no
extra cross-activation sharing permission. Exclusive `@mutable` and `@write`
fields are not copyable. Even when all fields are copyable, a record remains
affine unless declared `[copy]`.

Machine-valued fields and `some` packages follow the same multiplicity rules.
A mutable reference inside a package stays exclusive. Opening a package
creates no duplicate loan or cleanup authority; moves and allowed copies keep
the package witness association and exact borrowed places (see
[some package scope](some_packages.md#scope-escape-and-borrowing)).

## Property declarations

Lowercase bracket properties attach to a data declaration or type parameter, as
in `data Box<Value [copy]> [copy]`. They are separate from domain qualifications
and generate no callable behavior. The compiler derives `sized`, and checks
explicit `copy` and `linear` requests at the declaration, rejecting mismatches
rather than weakening them. Fields and locals never redeclare a type's
multiplicity: every use of `Value` gets the multiplicity fixed by `Value`'s declaration
and concrete generic arguments, which no conformance, provider, or lowering can
change.

Opaque boundary properties require accepted provider evidence. Ordinary
packages cannot attach structural properties to foreign types or grant
themselves opaque claims. Outside specified derived judgments, omitted
properties are not inferred, and there is no negative property syntax. Colon
bounds like `Value: copy` and detached attribute prefixes do not declare
properties. The property list admits `copy` and `linear`. Resource protocols
follow [the operation and storage rules](../resources/suspension.md), and
binding-local `[erased]` has its own
[relevance contract](../proofs/contracts.md#explicit-erased-bindings).

## Establishment and erasure

Initialized storage bits, an established semantic value, and a live ownership
obligation are distinct. Implicit zero-filling creates no linear obligation,
whereas explicitly constructing an all-zero linear value is legal and creates
the obligation whenever that value meets its type's validity rules. An explicit
[`..` literal](data_and_literals.md#explicit-field-omission) is ordinary
checked construction: it cannot fabricate a resource, and any linear value it
establishes carries its normal obligation. There is no universal zero-valued
consumed inhabitant and no requirement that linear types exclude zero.
[Default-domain gating](dependent_values.md#default-domains-and-zero-initialization)
separately governs when storage can be read as a value.

Use an ordinary sum such as `Empty | Live(Task<Value>)` for conditional ownership:
the live case owns the task obligation, while empty storage is not a fabricated
consumed task. Establishing one value creates one obligation; moves, calls,
returns, receives, and storage operations transfer it rather than copying it.

Logical facts may be reused or dropped where logic allows. Consumable
permission is an affine or linear Type carrier even when it occupies zero
bytes; zero size neither requires `[erased]` nor removes ownership. Explicitly
erased Type witnesses likewise keep their identity, multiplicity, validity, and
conservation. Resource-sensitive mathematics can model a linear object logic
without turning Omega's logical facts into consumable values (see
[proof erasure](../proofs/contracts.md#identity-availability-and-erasure)).

## Paths and control flow

The permission context tracks exact established places, multiplicity, access,
loans, lifetimes, and provenance. It is not a weakenable proposition catalog,
even if both analyses share a control-flow and place traversal.

Every normal path must account for every live linear obligation through a
transfer or an authorized terminal disposition. At every control-flow join,
predecessor paths must agree on the live ownership frontier. Independently
terminating outcomes may differ — success can consume an input while failure
returns it — provided each case matches its published contract. No path may
both consume an obligation and return it, or silently drop it.

[Process exit](process_exit.md#abandonment-and-survivors) explicitly ends its
bound domain by abandonment, including live linear obligations, rather than
acting as an ordinary consumer or proof of release. No post-exit frontier
merges into a returning branch, and no disposition receipt is fabricated.
Cross-domain survivor guarantees still demand their specified evidence;
domain-ending authority cannot waive them.

Partial moves leave unselected siblings live and make ancestor places unusable
for whole-value use or disposal. Transparent child paths neither duplicate a
nominal root obligation nor bypass a consumer restriction or selected automatic
cleanup: an occurrence with `allow_consumers` or `auto_cleanup` in its
effective `AccessPlan` cannot be partially moved, and only an authorized
consumer writing a complete consuming pattern can dismantle it. The compiler
rejects duplicate or overlapping moves. An owned extraction must identify the
unique moved element and keep its residual frontier; unsupported
runtime-indexed extraction cannot fall back to forgetting the root.

Source and result claims keep their provenance across calls, terminal
transfers, wrappers, and generic substitutions: a moved input returned inside
an outcome remains that same obligation. The compiler rejects ambiguous opaque
multi-resource output maps; matching bytes or types never prove transfer.
Terminal [claim paths and residuals](../terminal-psi/ownership.md) define
independent reconstruction and publication.

## Local type annotations

Every named local declares its type at the binding, even when initialized from
another local, a suffixed literal, or a machine with a known return type. Write
`let name: Type = value;` for a frozen runtime local or `mutable name: Type = value;`
for a writable runtime local (`const` remains strictly compile-time; `let
mutable` is retired), and the checker verifies the initializer against that
type. A local declared before initialization also writes its type.
[Data-decomposition patterns](patterns.md#irrefutable-data-bindings) bind
fields using the subject's declaration.

```omega
machine keep(input: i32 in Positive) -> i32 in Positive {
    let preserved: i32 in Positive = input;
    preserved
}
```

Here `input` already carries `Positive`. With a plain `i32`, the same initializer
fails even when the checker can prove `input > 0`; establishing membership requires
an authorized route such as `input as +Positive` with its premises proved.
`let preserved = input;` fails for either input. Ordinary
[generic argument inference](generics.md#structural-type-equations-and-inference)
still works inside the initializer.

## Owned local mutability

Mutating an established local's owned storage requires declaring it with
`mutable name: Type` (not `let name: Type`). This covers direct assignment, writes to
owned fields or array elements, and creating `@mutable` or `@write` loans to
those places. A callee cannot grant writable access that the caller's place
lacks. Initialization still follows ordinary establishment rules.

Machine parameter declarations are always immutable logical inputs and cannot
carry a `mutable` binding modifier (`machine update(mutable input: Type)` rejects): in a
signature, `mutable` appears only as exclusive borrow access (`@mutable Type`). A
body that needs a writable local copy of an owned by-value parameter declares a
`mutable` local with a distinct name (`mutable updated: Type = input;`).

Binding mutability is not deep immutability. A frozen `let` local holding an
existing `@mutable Type` or `@write Type` can use or reborrow that reference's
authorized referent without being `mutable` itself: replacing the reference
carrier and writing through it are separate operations. The same applies to a
reference stored in a record field.

By-value use still obeys multiplicity: copyable values copy, affine values
move, and linear values transfer with their obligations. A non-`mutable`
binding never blocks a legal move, and the receiver can bind the moved value
mutably. Neither `mutable` nor a move overrides loans, domain access, invariant
restoration, or other active restrictions. Atomic and externally mutable
storage keep their own operation and access rules and do not permit arbitrary
ordinary writes.

Writable-loan admission and
[fact validity](../terminal-psi/fact_validity.md#mutation-and-current-storage-facts)
are separate obligations: rejecting an illegal loan never excuses tracking the
writes of a legal one.

## Borrows and aliases

Reference types and borrow expressions both start with `@`. Each `@` adds one
layer: `@@Value` is a reference to a reference, and `@@target` borrows a borrow.
`mutable` or `write` sets the access granted by that layer.

| Source access | Authority |
| --- | --- |
| `@Value` | Shared observation under its loan contract. |
| `@mutable Value` | Exclusive observation and mutation. |
| `@write Value` | Exclusive mutation without observation of existing content. |

These are ordinary loan modes, not exemptions from
[domain-owned access policy](domains.md#domain-owned-read-and-write-authority).
Reader and writer lists restrict reads and writes of the exact qualified
subject, including a qualified field inside an owned parent. Code can forward a
restricted reference to an authorized machine; owning or borrowing it does not
activate that machine's grant. Authorized calls can delegate bounded access to
helpers through ordinary argument and reborrow rules. The permission context
tracks that authorization separately from multiplicity, loan mode, and
predicate facts. Returning or casting a reference cannot turn an
invocation-scoped grant into a permanent one.

Loans follow their own compatibility rules rather than being exact-once linear
values: shared loans can copy or reborrow, whereas exclusive loans cannot
overlap incompatibly. Passing a reference by value moves or copies its loan
carrier, not ownership of its referent. Borrowed arguments always refer to the
original storage, never a caller-side snapshot taken because the referent is
small.

`@write Value` requires an existing valid `Value`, not vacant construction storage.
Attenuating mutable access to write-only cannot be reversed back into readable
access, and exclusivity prevents reading old content through another alias.
Metadata, written inputs, and proof facts may assist a write, but loading the
referent may not. Displaced custody and invariant-window rules still apply.
[Structural access](../terminal-psi/structural_access.md) defines the full
operation and opaque-provider non-observation contract.

Reborrowing tracks exact immediate parent lineage: shared children freeze
parent mutation, and exclusive children suspend the matching parent branch.
Restoring parent access requires closing the entire child cohort, not just
retiring one alias name. A local's loan closes after the last use of that local
and every loan derived from it, not at block exit:

```omega
let first: @mutable u8 = @mutable items[0];
$first = 0;
items[0] = 1;        // accepted: `first` is not used again
```

Attenuating access never alters the parent's original authority.
[Loan compatibility](../terminal-psi/loans.md) specifies captured places,
formation proofs, lifetimes, closure order, and restored-use evidence.

[Source lifetimes](lifetimes.md) specify explicit binders, result elision, and
structural carried-loan transport across values and terminal transfers.

Suspension never ends a loan, restores parent access, or transfers referent
ownership. Borrowed arguments and retained loans stay live for the entire
incomplete call, including parked intervals, under
[loan and backing preservation](../resources/suspension.md#borrows-across-suspension).
Only ordinary checked closure and disposition paths on return, cancellation, or
replacement can release them. A final call in a transition arm gets no
exception and cannot reclaim backing its callee still needs.

## Borrowed-storage invariant windows

Moving an owned value out of a place reached through `@mutable` leaves that
place temporarily unestablished. This opens an ownership invariant window — not
permanent ownership of the borrowed referent or a new source mode. The move
transfers custody of the removed value to its destination and records a
restoration obligation on the original place and loan. The remaining storage
owns no second copy, and neither zero-filled nor stale bytes fill the hole.

While the window is open, code cannot read, borrow as a value, move again, or
dispose of the absent subtree, and ancestor places cannot be observed, passed,
transferred, or cleaned up as whole values. Disjoint established siblings stay
usable under ordinary loan and dependent-fact rules. Partial-move restrictions
— including nominal whole-value cleanup — still apply, and `@write` gains no
right to extract old content.

Assigning a valid owned replacement to that exact vacant place closes the
window. The replacement need not be the removed value, provided both values'
obligations are accounted for; the store has no old field value to dispose of.
Required type, domain, contained-loan, and parent-coupling obligations must
also be restored before any observation that relies on them; predicate evidence
alone cannot re-establish absent content.
[Carried-loan transport](lifetimes.md#carried-loan-transport) tracks loans in
the removed and replacement values independently.

Every return or terminal transfer from the region owing restoration, every
scope exit releasing its custody, and every restoration of the borrow to its
parent must close the window. Calls on the detached value or disjoint storage
follow the [boundary call rule below](#boundary-calls-during-restoration) and
ordinary [invariant-window fences](dependent_values.md#invariant-windows). At
joins, predecessors must agree on exact live ownership and open restoration
obligations; repairing one branch never repairs another.

Suspension must preserve the exclusive loan, exact hole, removed-value custody,
and restoration obligation without exposing the incomplete owner. Its resume
and cancellation paths must satisfy ordinary loan and cleanup contracts, or the
compiler rejects suspending with the window open. Recoverable failure never
cancels restoration debt. Crash and process exit follow their abandonment and
survivor contracts rather than inventing cleanup or rollback, and abandoning a
window proves no survivor safety.

This mechanism adds no placeholder value, runtime liveness flag, or special
swap syntax. Diagnostics identify both the opening move and the path or
observation requiring restoration.
[Terminal ownership](../terminal-psi/ownership.md#borrowed-storage-restoration)
reconstructs the window independently instead of trusting producer approval.

### Boundary calls during restoration

A boundary call can consume a value moved out of mutably borrowed storage. The
checker inspects the requirement's admitted contract together with the call's
arguments: both must prove that the call cannot observe or expose the
incomplete owner, and that every path handing the storage back restores it
first. Unknown access or outcomes force refusal, and the judgment must hold for
every implementation the requirement permits.

For example, in `connection.session = Tls::advance(connection.session);`, moving the
session leaves a hole until the assignment writes back the returned value. The
checker admits the call when it can touch only the detached session and its
outcomes allow restoration, and rejects it if a carried reference, callback, or
provider authority could expose the incomplete connection. `reaches none` alone
bounds service reach without answering those access questions.

`blocks?` / `blocks` alone lets the caller wait on the worker while holding
exclusive custody and does not require closing the window first. Suspension,
cancellation, recoverable failure, and abandonment keep the rules above.

## Consumers and cleanup

Each parameter's type determines ownership: `value: Value` takes an owned value,
while `value: @Value` and `value: @mutable Value` take references. A qualified machine
name adds no hidden argument or ownership category, and every call preserves
the parameter's transfer, loan, cleanup, and disposition obligations. For
example, `Resource::close(move resource)` transfers ownership to a consuming
`resource: Resource` parameter, whereas `Resource::inspect(@resource)` does
not. There is no terminal-consumer annotation and no inference from machine
names.

If a call returns an outcome carrying the obligation, ownership transfers back;
returning normally without it requires an authorized disposition inside the
callee. Pending or failure outcomes of incomplete consuming operations keep the
live input instead of discarding it. Passing a borrowed argument never turns a
call into an owned consumer.

Affine values allow eligible automatic cleanup; linear values allow it only
when the type owner declares that exact plan as a valid terminal disposition.
A cleanup hook must return normally — infallible, nonblocking, non-suspending,
free of abnormal outcomes — and need no runtime authority beyond its explicit
value parameter. Termination alone is not enough: the hook's transitive
contract must exclude both process exit and crashes. At the death edge, the
compiler transfers ownership of the value to the selected machine's `value: Value`
parameter just like a consuming call.
[Nominal cleanup](../terminal-psi/ownership.md#nominal-cleanup) governs both
the cleanup edge and ordinary consuming early-disposal calls.

The data declaration's owning package authorizes consumer restrictions and
automatic cleanup through the default or named domain's
[`access` policy](domains.md#domain-selected-automatic-cleanup)
(`|access|::allow_consumers` and `|access|::auto_cleanup`, or the core
shorthands `ConsumedBy`, `ConsumedByAny`, and `DroppedBy`). Inheritance and
conjunction intersect consumer allowlists and allow zero or one distinct
resolved automatic cleanup machine application: identical selections merge and
differing selections conflict, with no overrides or sequencing. A cleanup
operation is an independent static machine taking exactly one owned parameter
(`value: Value`), not a data-owned method. Exact owner, type, and disposition
identity — not a receiver flag or `Value::drop` name lookup — selects the
cleanup edge. An ordinary machine named `drop` has no special meaning.

Because cleanup or consumer-restricted retirement ends the value, an owned
subject moves and passes through calls like any owned `Value`, ending at one
explicit place: a complete consuming pattern inside an authorized consumer that
dismantles the wrapper into its owned components.

```omega
LeaseAccess satisfies AccessPolicy {
    machine plan(subject: |reflect|::TypeSchema) -> AccessPlan {
        mutable plan: AccessPlan = |access|::new_plan(@subject, Issuance::Unrestricted);
        |access|::allow_consumers(
            @mutable plan,
            [|reflect|::callable(end_lease), |reflect|::callable(into_parts)]
        );
        |access|::auto_cleanup(@mutable plan, |reflect|::callable(end_lease));
        plan
    }
}

data Lease [linear]
    access LeaseAccess {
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

Here `end_lease` is the selected automatic cleanup, and `give_back` consumes
both components by value (which a reference to the lease could not provide).
`into_parts` is also listed in `allow_consumers` and hands the components back
to its caller without invoking cleanup. A linear type that forbids automatic
scope-exit cleanup omits `auto_cleanup` and lists only its explicit consumers
(for example, `access ConsumedByAny<2, [|reflect|::callable(commit), |reflect|::callable(rollback)]>`),
while a type whose sole consumer is its automatic cleanup uses
`access DroppedBy<|reflect|::callable(end_lease)>`.

**Who may write the pattern.** When a subject's effective `AccessPlan`
declares consumer restrictions (`allow_consumers`, including via `ConsumedBy`,
`ConsumedByAny`, or `DroppedBy`), the compiler accepts a complete consuming
pattern on that owned occurrence only inside an exact machine or
trait-requirement invocation authorized by every applicable `allow_consumers`
rule. Everywhere else it rejects, even if the fields are visible and even in
the carrier's own package. Authority comes from the exact authorized
declaration, not call site, package membership, instantiation, or inlining, so
neither sibling helpers nor a foreign generic helper gain dismantling
permission unless listed. Private consumer and cleanup machines remain
non-selectable externally under the
[private-route rule](../resources/authority.md#private-issuer-routes), while
public consumers and automatic scope-exit cleanup remain usable. Other packages
must call public consuming operations supplied by the owner or rely on an
eligible automatic cleanup.

**What the permission is.** It authorizes ending the nominal wrapper and
nothing else. It grants no read, write, take, establishment, loan, or resource
authority; all access policies, qualifications, and backing rules on the
components still apply. Owning a wrapper around another package's protected
resource never permits dismantling that resource.

**What the pattern does.** It consumes the whole value and splits its active
structure under ordinary ownership rules. The wrapper's nominal cleanup
obligation ends there, leaving no `Value` to clean up. Bound components become
ordinary owned values, while components ignored with `_` or `..` keep their own
disposal obligations and run their own cleanup. Independent obligations carried
on the whole occurrence — such as capacity claims, provider completions, or
backing custody — must transfer to a resulting owner or settle legally; the
pattern cannot erase them. Projected moves such as `move value.field` do not
trigger this transition and still reject.

**Before the pattern.** The value keeps its type and cleanup. Letting an intact
value reach a death edge invokes its selected cleanup, even inside the cleanup
machine itself. That generated call counts as an ordinary call for
[termination](termination.md#calls-and-productive-loops), effect, reach, and
stack checks, so a cleanup machine that lets its subject die whole fails
termination checking and rejects.

**The selected machine.** It is an ordinary static machine returning unit.
Source code may call it directly with an owned argument, disposing of the value
just as a death edge would. The eligibility restrictions above cover the entire
machine, including every call it makes and every remaining component's
disposal. Explicit consumers like `into_parts` are not bound by those
restrictions and carry ordinary contracts.

**In place.** The transfer and partition move ownership, not bytes. A subject
whose address must stay pinned under a live loan stays in its storage across
the transfer, pattern, component uses, and component disposal; storage retires
only once nothing depends on it. Returning a component is legal only when the
result preserves the backing and address stability that component requires.

Every owned death edge produces an internal contextual cleanup row separating
Type-side disposition eligibility, proposition prerequisites, operational
effects/reach/work, and derived guarantees. Prerequisites must be proved
locally or authored in `requires`; neither public nor private body analysis can
invent new caller demands. Generic rows stay symbolic until substitution
supplies exact structural plans and contracts. Containers need no nominal
`Disposable` bound, and instantiating a container with an element lacking legal
disposition rejects. Diagnostics point to the authored access policy and death edge, not an internal
synthesized predicate.

Cleanup promises only its owner's disposition, never durable output or protocol
completion. Fallible or coordinating work uses explicit `flush`, `close`,
`commit`, `finish`, or cancellation/settlement calls with ordinary result
contracts. `suspends`/`suspends?` and `blocks`/`blocks?` acknowledgements apply
where needed but never discharge custody. A task without automatic disposition
must be finished or transferred; `request_cancel` keeps its claim. Scope exit
never implicitly waits on, detaches, or drops a bound task, and requiring use of
returned results alone does not enforce that lifecycle.

Automatic abandonment requires a contract declaring implicit disposal harmless.
A claim whose loss permanently leaks external capacity stays linear with an
explicit terminal choice: release it, or take an authorized abandonment path
that records the loss. Deployment policy may forbid abandonment independently of
memory safety. Enqueuing deferred reclamation transfers the obligation rather
than discharging it; the queue needs capacity, servicing, progress, and
resource contracts covering eventual discharge.

## Construction and disposal order

Assignment follows the
[destination-first schedule](expressions.md#evaluation-schedule): capture the
destination place, evaluate the replacement, then install the replacement under
ordinary ownership rules. Displaced-value cleanup and installation both target
that captured place even if the right-hand side mutates its selector. Capturing
neither disposes of nor moves the old value, and never waives loans or
backing-lifetime obligations keeping the destination valid.

Independent roots clean up in reverse declaration order, so later locals drop
before earlier by-value parameters. Selected nominal cleanup runs first, then
any remaining fields clean up structurally; only the active sum payload exists.
Borrow and ownership dependencies must respect this order — an owner cannot die
before a cleanup that depends on its borrow. Any other release order needs an
explicit owner or consumer, never runtime tracking of acquisition history.

Named record and case literals establish fields once in source order.
Abandoning partial construction disposes of the established prefix in reverse
establishment order; partial call-argument staging does the same. Once
construction completes, aggregate cleanup instead uses recursive reverse
declaration order. Canonical field identity and physical layout never reorder
evaluation or partial-construction cleanup.

[Indexed erased linear custody](../resources/indexed_custody.md) (`Each`) tracks
runtime-count obligations—including established elements in
[core memory](../resources/memory.md#placement-views-and-bulk-transitions)—through
an erased ordered custody summary. An explicit consuming traversal discharges
obligations one at a time while preserving the remaining `Each`, with no runtime
ownership bitmap. Mutable element borrows use standard restoration windows:
removing a cell either compacts the dense occupied range or replaces the element
before closing the loan, while permanent holes require an explicit optional
element type.

Fixed array literals establish elements in ascending index order and clean the
statically known live residual set in descending order, recursively, skipping
moved elements. Authored moves execute in source order. No runtime liveness
bitmap or data-dependent cleanup loop replaces this static schedule. Each
normal edge carries its exact transfers and cleanup, whereas a crash has no
cleanup successor.
[Calls and outcomes](../terminal-psi/calls_and_outcomes.md) separately govern
successful completion and budget suspension without replaying committed
transfers.

## Content and ownership

Whole-claim conservation requires neither dependent types nor divisibility.
Only an exact qualification's owner-unique `Measure<Owner, Algebra>` projection adds
[measure conservation](../resources/measure.md). Its n-ary theorem
supplements whole-claim accounting; per-child containment or matching scalar
totals cannot rule out overlapping children. Retired content leaves checked
custody without necessarily implying destruction or reclamation.

Borrowed subranges and access views can share one owned root without splitting
its content, whereas independently owned children require conservation. Merging
cannot restore discarded permissions; authority that must return needs its own
loan or claim. A counted pool of `count` units is not a protocol requiring delivery
to `count` distinct destinations.

Copyability alone grants no concurrent sharing permission. Erasure and dropping
qualifications preserve outstanding loans and claims. Multiplicity may leave
executable representation only after complete ownership and cleanup checking,
and artifacts keep the required conservation evidence. Every published
permission event needs exact realization or a checked no-code reason; missing
or invalid realization cannot publish a partial permission ledger.
