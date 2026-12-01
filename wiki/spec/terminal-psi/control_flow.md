# Control flow and ranking

Terminal control is an explicit graph of typed blocks, `Jump` and `Conditional`
edges, successor arguments, and terminals. Cycles introduce no separate loop
language, implicit induction variable, or optimizer-owned progress rule.
[Calls and outcomes](calls_and_outcomes.md) defines exits and suspension;
[ownership](ownership.md) defines transfers and cleanup.
[Source termination](../language/termination.md) separates published guarantees
from private ranking witnesses and provider progress premises.

## Graph and frontier

Source nested machines have already undergone lexical resolution and explicit
argument elaboration. Terminal machine identities are flat; no runtime lexical
parent, captured environment or special source-state invocation survives.
Ordinary calls retain a continuation, while terminal calls forward completion.
An implementation may inline/fuse them into these blocks only while preserving
each invocation's checked contract, argument transfer, loans and cleanup.

Recursive components are reconstructed across machine calls as well as within
lowered block graphs. Constant-stack terminal cycles may become block backedges;
that transformation preserves their joint ranking/progress evidence and resource
accounting. Source nesting does not bound the component or justify any edge.

The verifier derives each strongly connected component (SCC) from the actual
graph, including its members, entries, exits, and internal edges. Component
identity binds the owning machine and canonical topology. A producer may cite
that identity, not assert a different topology. Reducibility is an optimizer
classification, not an execution-legality condition.

Every reachable block and edge participates in dominance, successor binding,
and frontier checking, including exits downstream of cycles. Scalar arguments
match the complete target telescope; their values may differ across arrivals.
Structural arrivals agree exactly on places, claims, partial custody, and
cleanup debt. Deterministic transfer and comparison of all arrivals establish
the ownership fixed point. An acyclic scheduling remainder cannot hide an exit.

An edge performs only its authored transfers and discards. Closing a cycle
does not itself dispose anything. Cleanup belongs to a real exit or explicit
discard. Selected scalar operands materialize before structural cleanup and
successor binding commit.

`StructuralCase` observes the sum selected by a structural path from its live
root place. An empty path selects the whole root. The complete declared case
roster determines its successors independently of case count; a one-case sum
needs no discriminator branch. Selected payload fields become scalar parameters
on that case's edge before cleanup. Observing a projection does not consume its
carrier or prevent forwarding a surviving root loan. Every enclosing `Case`
segment still requires unchanged active-case evidence at that exact root and
path; byte layout alone does not grant payload access.

An indexed discriminator's bounds belong to that terminator's execution site:
after its block's operations and before choosing an outgoing case edge. Each
runtime selector retains its own bound against the array or live view its prefix
selects, including the lower bound for a signed selector. Evidence attachment
and native realization preserve that original checked site when control-flow
rewrites move the terminator into another block. Neither block entry nor one
chosen edge can stand in for the shared read. This coordinate adds no separate
work charge, ownership event, or enduring case fact about indexed storage.

`EliminateEmpty` observes a live, readable structural source at an exact path
whose declared value domain is proved empty. A final `Case` segment denotes
that selected case's payload namespace, rather than a separately stored value.
Every case segment still requires unchanged active-case evidence at the exact
root and prefix. A reference descriptor is not its referent; observing the
referent requires an explicit valid `Referent` crossing. Missing declarations,
unknown inhabitedness, and an unproved predicate never establish emptiness.

The terminal has one edge with no normal successor. It produces no value,
returns no result, transfers no claims or ownership, performs no cleanup, and
publishes no crash route. Checking and separate admission reconstruct the
positive emptiness judgment from the actual declarations and source path.
An omitted impossible source arm can therefore retain its declared dispatch
edge to a block ending in this observation; the full case roster stays intact.
An implementation may prune that proved impossible block when emitting code,
but it cannot turn the observation into a normal result or a crash permission.

Native realization keeps the root's custody and full storage extent distinct
from the selected sum's layout. Tag and payload coordinates include the subject
projection, including fixed-array elements and nonzero record-field offsets.
Native displacement staging changes the encoded address, not those semantic
coordinates.

## Safety and progress

A productive component that declares `terminates?` may remain unranked and
execute indefinitely. Safety checking does not prove termination; an unranked
cycle without `terminates?` rejects. All normal returns, including returns
after a cycle, must establish the published guarantees. An infinite path has
no normal return; it does not supply facts to paths that do return.

A fact from an acyclic prefix or one iteration is not a loop invariant.
Proof scheduling may cut edges only in its working graph, not executable
semantics, and must not assume the omitted incoming facts at those targets.
General invariant evidence must be checked before importing its conclusions.

A scalar block invariant is a semantic row identifying a machine, destination
block, scalar predicate, and one obligation for every actual incoming edge.
There is one row per block; multiple assertions form a conjunction. Predicate
scope contains immutable scalar machine formals, destination scalar parameters,
and scalar storage observations rooted at machine structural parameters or that
destination's own structural parameters. A predicate the checker infers also
has in scope each block parameter whose binding dominates the destination,
each integer operation result whose definition does, and each dominating
Boolean result that is not defined by a pure scalar comparison (external calls,
byte-view comparisons and predicates, and Boolean field reads). This includes
exact integer snapshots established on the normal return of a dominating call.
Every arrival passes their definition, so guards over these values can cross
the join that `&&` lowers to. Each later read still needs its own reaching
storage version. An operation-created place, another
block's local that does not dominate the destination, a branch-local value, a
result pseudo-value, or an opaque or structural predicate cannot gain scope
through an assertion. Storage observations
denote current contents and remain subject to exact write invalidation; they
are not immutable invocation-entry snapshots.
The machine entry cannot carry a row: invocation supplies the machine's declared
preconditions rather than an explicit control-flow edge.

Every arrival proves the predicate under simultaneous destination-parameter to
actual-argument substitution, before destination hypotheses become available.
At an acyclic destination, the checked predicate augments the intersection of
ordinary incoming facts. At a cyclic scheduling cut, only checked invariant
predicates enter as induction hypotheses; prefix facts are discarded. Initial
and preserving arrivals, including cut edges, all remain proof obligations.
Conjunctions expose their unconditional leaves as facts; disjunctions and
implications remain whole. Arrival obligations still prove the full predicate.
Inclusive integer ranges are ordinary conjunction predicates in this same
roster, not a separate induction mechanism.

The complete group and all operation obligations must check before the module
grants authority. Missing or duplicate arrivals, wrong scope or carriers, and
stale edge coordinates reject. Structural-case arrival substitution
is outside this scalar roster and rejects explicitly.

Invariant induction is distinct from ranking. A decreasing rank does not grant
an arithmetic safety bound. Each partial operation still proves its own safety
from facts available before it executes; its result equation is available only
after that obligation. Invariant preservation cannot use an operation's result
to establish that same operation's safety.

A ranking declaration binds a well-founded relation, block ranks, and every
derived in-component edge. Source measures normalize to this relation and its
comparisons. Checking establishes well-foundedness and each comparison;
authorized consumers reuse the trusted producer's judgment under
[Psi admission](product.md#publication-and-separate-consumption). Receipt does not
search for a measure or repeat the proof. For the natural-rank form:

| Edge role | Required comparison |
| --- | --- |
| Preserving implementation step | `successor_rank <= source_rank` |
| Strict descent | `successor_rank < source_rank` |

Removing strict edges must leave an acyclic graph: every cycle encounters
descent, not just the cycles selected by a traversal. Preserving implementation
steps obey the same joint every-cycle descent rule as source machine transfers;
there is no separate source-state decrease rule.

Rank substitution follows the actual selected scalar and structural successor
arguments. A length observation belongs to its descriptor binding; rebinding
the descriptor cannot reuse the previous observation as the new extent. A
computed integer subject retains its input bindings, constants, carrier, and
ordered operations, including each arithmetic policy and its formation
obligations. Substitute the actual arguments into this same expression on
every arrival. Grouping that leaves the operation tree unchanged preserves
the witness. Changing a policy, reordering operands or reassociating partial
operations changes it, even if some inputs yield the same number. For example,
`K - n - 1` checks both subtractions. Its final value cannot justify an
undefined intermediate. The selected view participates in witness identity:
an authored saturating subtraction and the bounded-distance view can compute
the same number while selecting different views. The bounded-distance view
uses unsigned saturating subtraction, producing zero at or beyond its limit. A rank's carrier is any fixed-width integer type: a
signed carrier is a finite order too, and its sign enters the relation identity.

One grouped control judgment covers each reconstructed component, with a shared
well-foundedness question and comparison obligations for every internal edge.
Rank bindings and comparisons enter proof-question identity separately from topology.
Missing, surplus, reordered, or substituted edge claims reject. A rewrite changing
topology, carried state, or decrease edges invalidates the old judgment and requires
verification again. Ranking alone grants neither a quantitative
[logical-work bound](../resources/logical_work.md) nor native realization.

## Proof-only recursion

A proof-call component is not an executable control-flow SCC. Its semantic key
binds the rank relation, closed finite-inductive proof-type graph, member
contracts and rank parameters, and exact statement/expression/transition call
coordinates. A strict structural-subterm path must be nonempty, resolve every
field, and return to the component's rank type. It grants no runtime layout.

The verifier reconstructs one ranking-relation identity, one well-foundedness
question, and one decrease question per call row during checking. Reuse of
established judgments follows the
[admission rules](product.md#publication-and-separate-consumption).
Component acceptance remains distinct from flat contract checking.
Source production retains the complete reachable proof-call closure and exact
hermetic declaration identities, not frontend handles. The general citation
rules belong to [mathematical proof contracts](../proofs/contracts.md#citation-and-induction).

## Correspondence

Terminal obligations establish the stated Terminal semantics, not that a producer
compiled the intended source. Source-to-Psi correspondence and Psi-to-target
refinement are separate obligations. Producer identity substitutes for neither.
