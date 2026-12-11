# Control flow and ranking

Terminal control flow is an explicit graph of typed blocks, `Jump` and `Conditional` edges, successor arguments, and terminators. Cycles add no separate loop construct, implicit induction variable, or optimizer-owned progress rule. [Calls and outcomes](calls_and_outcomes.md) defines exits and suspension; [ownership](ownership.md) defines transfers and cleanup; [source termination](../language/termination.md) separates published guarantees from private ranking witnesses and provider progress premises.

## Graph and frontier

Nested source machines have already gone through lexical resolution and explicit argument elaboration. Terminal machine identities are flat: no runtime lexical parent, captured environment, or special source-state call survives. Ordinary calls keep a continuation, while terminal calls forward completion. An implementation may inline or fuse them into blocks only if it preserves each call's checked contract, argument transfers, loans, and cleanup.

The verifier finds recursive components across machine calls as well as inside lowered block graphs. Constant-stack terminal cycles may become block backedges while preserving their joint ranking, progress evidence, and resource accounting. Source nesting neither bounds a component nor justifies an edge.

The verifier derives every strongly connected component (SCC) from the actual graph, including its members, entries, exits, and internal edges. Component identity binds the owning machine and canonical topology; a producer may cite that identity but cannot assert a different topology. Reducibility is an optimizer classification, not an execution legality rule.

Every reachable block and edge participates in dominance, successor binding, and frontier checking, including exits downstream of cycles. Scalar arguments must match the target telescope, though their values may vary across arrivals. Structural arrivals must agree exactly on places, claims, partial custody, and cleanup debt. Deterministic transfer and comparison of all arrivals establish the ownership fixed point. An acyclic scheduling remainder cannot hide an exit.

An edge performs only its authored transfers and discards. Closing a cycle disposes nothing on its own; cleanup belongs to a real exit or explicit discard. Selected scalar operands materialize before structural cleanup and successor binding commit.

`StructuralCase` inspects the sum at a structural path from its live root place (an empty path selects the whole root). The complete declared case roster fixes its successors regardless of case count; a one-case sum needs no discriminator branch. Selected payload fields enter that case's edge as scalar parameters before cleanup. Inspecting a projection does not consume its carrier or block forwarding a surviving root loan. Every enclosing `Case` segment still needs unchanged active-case evidence at that exact root and path; byte layout alone grants no payload access.

An indexed discriminator's bounds belong to the terminator's execution site: after the block's operations and before selecting an outgoing case edge. Each runtime selector carries its own bound against the array or live view its prefix selects, including the lower bound for a signed selector. Evidence attachment and native realization must preserve that checked site even when control-flow rewrites move the terminator to another block. Neither block entry nor one chosen edge can stand in for the shared read. This coordinate adds no separate work charge, ownership event, or lasting case fact about indexed storage.

`EliminateEmpty` observes a live, readable structural source at a path whose declared value domain is proved empty. A final `Case` segment names that case's payload namespace rather than a separate stored value. Every case segment still needs unchanged active-case evidence at the exact root and prefix. A reference descriptor is not its referent; observing the referent requires an explicit valid `Referent` crossing. Missing declarations, unknown inhabitedness, and unproved predicates never prove emptiness.

`EliminateEmpty` is a single-edge terminal with no normal successor. It produces no value, returns no result, transfers no claims or ownership, runs no cleanup, and publishes no crash route. Checking and separate admission reconstruct the positive emptiness judgment from the actual declarations and source path. An omitted impossible source arm can therefore keep its dispatch edge to a block ending in `EliminateEmpty`, preserving the full case roster. Code generation may prune that proved-impossible block, but cannot turn it into a normal result or a crash permission.

Native realization keeps the root's custody and full storage extent distinct from the selected sum's layout. Tag and payload coordinates include the subject projection, including fixed-array elements and nonzero record-field offsets. Native displacement staging changes the encoded address, not those semantic coordinates.

## Safety and progress

A productive component declaring `terminates?` may stay unranked and run indefinitely. Safety checking does not prove termination; an unranked cycle without `terminates?` rejects. Every normal return, including one after a cycle, must prove its published guarantees. An infinite path never returns and contributes no facts to returning paths.

A fact from an acyclic prefix or a single iteration is not a loop invariant. Proof scheduling may cut edges only in its working graph, never in executable semantics, and must not assume omitted incoming facts at those targets. Any general invariant evidence must be checked before importing its conclusions.

A scalar block invariant is a semantic row naming a machine, destination block, scalar predicate, and one obligation per actual incoming edge. Each block has at most one row, with multiple assertions combined as a conjunction. Predicate scope includes:
- Immutable scalar machine formals.
- Destination scalar parameters.
- Scalar storage observations rooted at machine structural parameters or that destination's own structural parameters.

A predicate the checker infers also has in scope dominating block parameters, dominating integer operation results, and dominating Boolean results not defined by a pure scalar comparison (external calls, byte-view comparisons and predicates, and Boolean field reads). This includes exact integer snapshots established on the normal return of a dominating call. Because every arrival passes those definitions, guards over them can cross the join that `&&` lowers to, though each later read still needs its own reaching storage version. Operation-created places, non-dominating locals from other blocks, branch-local values, result pseudo-values, and opaque or structural predicates cannot enter scope through an assertion. Storage observations read current contents and follow normal write invalidation; they are not immutable entry snapshots. Machine entry cannot carry a row because invocation supplies preconditions directly rather than through a control-flow edge.

Every arrival proves the predicate under simultaneous substitution of destination parameters with actual arguments before destination hypotheses take effect. At an acyclic destination, the checked predicate adds to the intersection of incoming facts. At a cyclic scheduling cut, only checked invariant predicates enter as induction hypotheses, and prefix facts are dropped. Both initial and preserving arrivals, including cut edges, stay proof obligations. Conjunctions expose their unconditional leaves as facts, while disjunctions and implications stay whole; arrival obligations still prove the full predicate. Inclusive integer ranges are ordinary conjunction predicates in this same roster, not a separate induction rule.

The whole group and all operation obligations must pass before the module grants authority. Missing or duplicate arrivals, wrong scope or carriers, and stale edge coordinates reject. Structural-case arrival substitution sits outside this scalar roster and rejects explicitly.

Invariant induction is separate from ranking. A decreasing rank never proves an arithmetic safety bound. Each partial operation must still prove its own safety from facts available before it runs; its result equation becomes available only after that check, so invariant preservation cannot use an operation's result to prove that same operation safe.

A ranking declaration binds a well-founded relation, block ranks, and every derived in-component edge. Source measures normalize to this relation and its comparisons. Checking verifies well-foundedness and every comparison; authorized consumers reuse the trusted producer's judgment under [Psi admission](product.md#publication-and-separate-consumption) without searching for a measure or replaying the proof. For natural ranks:

| Edge role | Required comparison |
| --- | --- |
| Preserving implementation step | `successor_rank <= source_rank` |
| Strict descent | `successor_rank < source_rank` |

Removing all strict edges must leave an acyclic graph: every cycle must hit a strict descent, not just cycles a particular traversal happens to pick. Preserving implementation steps obey the same joint every-cycle rule as source machine transfers, with no separate source-state decrease rule.

Rank substitution uses the actual selected scalar and structural successor arguments. A length observation belongs to its descriptor binding, so rebinding the descriptor cannot reuse an older observation as the new extent. A computed integer subject keeps its input bindings, constants, carrier, and ordered operations, including each arithmetic policy and formation obligation; every arrival substitutes actual arguments into this same expression. Grouping that leaves the operation tree unchanged preserves the witness, whereas changing a policy, reordering operands, or reassociating partial operations changes it even if some inputs yield the same number. For example, `limit - count - 1` checks both subtractions, and its final value cannot justify an undefined intermediate. The selected view enters witness identity too: an authored saturating subtraction and the bounded-distance view can compute the same number while naming different views. The bounded-distance view uses unsigned saturating subtraction, returning zero at or beyond its limit. A rank may use any fixed-width integer carrier; signed carriers also form finite orders, and their sign enters the relation identity.

One grouped control judgment covers each reconstructed component, combining one well-foundedness question with comparison obligations for every internal edge. Rank bindings and comparisons enter proof-question identity separately from topology. Missing, extra, reordered, or substituted edge claims reject. Any rewrite that changes topology, carried state, or decrease edges invalidates the old judgment and requires re-verification. Ranking alone proves neither a [logical-work bound](../resources/logical_work.md) nor native realization.

## Proof-only recursion

A proof-call component is not an executable control-flow SCC. Its semantic key binds the rank relation, closed finite-inductive proof-type graph, member contracts and rank parameters, and exact statement, expression, and transition call coordinates. A strict structural-subterm path must be nonempty, resolve every field, and return to the component's rank type; it grants no runtime layout.

During checking, the verifier reconstructs one ranking-relation identity, one well-foundedness question, and one decrease question per call row. Reuse of established judgments follows the [admission rules](product.md#publication-and-separate-consumption), and component acceptance stays separate from flat contract checking. Source production keeps the full reachable proof-call closure and hermetic declaration identities rather than frontend handles. General citation rules live in [mathematical proof contracts](../proofs/contracts.md#citation-and-induction).

## Correspondence

Terminal obligations prove the stated Terminal semantics, not that a producer compiled the intended source. Source-to-Psi correspondence and Psi-to-target refinement are separate obligations, and producer identity substitutes for neither.
