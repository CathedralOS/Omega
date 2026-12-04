# Terminal fact validity

These rules decide when a fact can justify a later obligation in Terminal Psi. Psi checking applies them to operation, call, crash-site, and arrival obligations, and the Omega optimizer applies them when consuming checked facts. See [product](product.md), [encoding](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md), and [observations](observations.md); runtime cycles follow [control flow and ranking](control_flow.md).

## Establishing facts on receipt

The [product admission contract](product.md#publication-and-separate-consumption) governs when a consumer may reuse producer-established judgments. A trusted producer's exact artifact keeps their subjects, substitutions, and assumption dependencies, and later stages preserve the validity rules below. A theorem name or success flag from an untrusted artifact grants no premise.

Receipt requires neither rediscovering source theorems nor replaying carried certificates; the local kernel stays in source proving. Canonical proof encoding alone proves neither the encoded judgment nor its link to an executable operation.

The interpreter enforces operation checks on actual values, storage, and permissions even for trusted artifacts. Untrusted interpretation, when admitted under containment, cannot use asserted facts to skip those checks or gain host authority, and proves no arbitrary logical claim. Optimization and native lowering may consume producer judgments only from trusted input.

## Premise availability

A premise must dominate its use and hold on every path reaching it. Acyclic logical order alone does not make a premise available.

- An acyclic join introduces a merge token only when every predecessor holds the matching valid token; a fact from one arm does not cross a join.
- Cyclic reconvergence requires checked invariant establishment and preservation, not the acyclic merge rule.
- Scalar block invariant arrival questions come from the semantic predicate roster and every actual incoming edge. Each question substitutes actual successor arguments simultaneously into the scoped predicate, and every arrival must pass before the destination predicate can justify downstream obligations. Integer ranges use this same rule.
- Each successor applies its own argument-to-parameter substitution.
- A partial operation establishes its result equation only on its normal successor, after its safety obligation passes. That equation cannot justify the operation that produces it.
- A primitive read may equate its copied SSA result with a reaching stored SSA value only when every actual predecessor delivers that same value. Potentially aliasing writes, unknown call effects, missing reaching-value evidence, and unproved cyclic arrivals block this equation. The checker verifies store/read types and dominance independently. Later writes cannot change either captured SSA value. This rule adds neither symbolic store summaries nor a floating-point equality rule.

The scalar block-predicate rule generalizes range induction to matching-token merges without forming unions of path facts. It requires exact predicate formation and scope, exhaustive arrival reconstruction, checked arrival derivations, simultaneous substitution, and the existing cyclic cuts. No branch-local identity becomes a destination premise. This revision claims no proved universal composition theorem.

Call coverage builds one exact obligation for each callee `requires` clause. Instantiation checks arity, binder kinds and types, capture-free positional substitution, pre/post versions, moves and reborrows, outcome guards, crash routes, and evidence lifetimes. Missing a clause and substituting the wrong caller term are distinct errors.

## Equality relations

[Equality bridge evidence](../proofs/contracts.md#equality-bridges-and-comparison-facts) licenses only its checked direction for the selected operation, subjects, and instantiation. A true executable comparison is not generic identity. Synthesized structural comparison evidence keeps field selections and active case guards, and float leaves keep IEEE truth conditions. Raw float identity compares representation bits and cannot be inferred from payload-erased meaning equality. Pure call congruence requires the same admitted operation and unchanged argument values, including observed referent versions. Results from other call frames need checked exact substitution; a different value version or implementation gives no interchangeable fact.

## Borrowed read dependencies

Under `shared-observation-denotational-content`, an admitted predicate's argument state includes the borrowed storage it actually reads: exact places, backing identity, value versions, and access/loan conditions. A reference carrier's identity does not mean its referent contents stayed unchanged. Apply these dependency rules recursively through record fields, slice and array elements, and nested reference paths instead of rejecting an entire type because it contains a reference.

Reading slice length depends on that metadata value, not automatically on elements or their referents. Reading one field does not observe an unused reference field. Following a reference depends on the selected referent identity and observed contents version, including intermediate path selections. Input validity, lifetime, qualifications, custody, and access stay required even for unread fields.

Direct and helper reads compose through sound checked summaries and exact actual-argument substitution. A known metadata-only summary keeps that precision. An unknown read footprint is conservative, never empty; a missing summary never justifies assuming no reads or no dependence on reachable storage. A proof needing unavailable stability or place correspondence has no such premise.

Call congruence and reused result facts require all relevant observed state to remain valid. Overlapping or potentially aliasing writes invalidate facts about current storage; proved-disjoint writes keep them. A fact about an earlier captured value does not carry over to current storage just because the same pointer or source expression appears again. Shared loans follow their normal scope and compatibility rules, not permanent transitive immutability.

External, device, and atomic observations need their own stability contract or must reason about a captured observation; atomicity alone does not make reads repeatable. This rule grants no reference escape, resource duplication, canonical generic atom, or permission to evaluate a runtime borrowed graph as a compile-time constant. See [proof admission](../proofs/contracts.md#borrowed-proof-inputs) and [access supply](../resources/access.md).

## Restored scalar values

Under `restored-scalar-value-facts`, a valid initialized ordinary storage place at entry supplies its reaching value version without needing a store inside the body. A body read equals that entry version only when both the place and the absence of intervening writes are proved; missing evidence never authorizes inventing an entry value or zero.

For integer copies `copied` and `saved` of that same version, their equality survives later writes to the original storage. Storing `saved` back introduces an equality for the new storage version at that destination, so a guard on `copied` can prove bounds on a later read of the restored version. The proof keeps both equalities and checks dominance, actual selectors, write effects, and all predecessor obligations; matching source-path spellings alone never equate entry and current storage.

Unknown interference or an unproved place/value link prevents using the equality. When bounded analysis hits its limit, it must ask for a fresh proof rather than assuming restoration. Floating-point observation and equality rules stay unchanged.

## Mutation and current-storage facts

A call's write frame invalidates facts about overlapping current storage. Postconditions or sound local summaries may establish facts for the new value version. Facts about an earlier captured value remain true of that snapshot, not automatically of current contents. Proved-disjoint sibling places keep their facts.

Omitting `mutable` on a binding does not prove every reachable place is stable: an immutable reference carrier can still point to writable storage. Always check the exact place, loan authority, and value version. [Writable-loan admission](../language/ownership.md#owned-local-mutability) does not replace this check; a legal writable call must not leave a stale current-value fact alive to prove an exit contract. Literal and computed initializers follow the same rule.

## Entry facts and crash coverage

Entry hypotheses bind exact invocation formals or structural entry paths with their types and access; current body values are not entry snapshots. Under [contract inputs](../language/state_contracts.md#contract-inputs-and-working-values), by-value names in postconditions and declared crash-route guards keep their invocation input identities even when executable bindings are mutable. Record the entry link from input to working value, and version later working-storage writes separately. Caller substitution and body verification must refer to the same inputs, while borrowed observations use their proper storage revisions rather than a fabricated deep snapshot. Nested-machine requirements never become ambient invocation-entry assumptions. A block parameter equals a forwarded formal only when every incoming edge proves the same typed origin; unknown, conflicting, or unproved cyclic origins supply no equality.

Direct crash-site checking proves every asserted guard from entry and pre-terminator facts on every incoming path. A checked contradiction may close an impossible path. Neither the site guard nor producer evidence becomes an assumption, and all-crash bodies still keep their entry contracts.

Entry-only call-ceiling coverage proves the same-cause union of published alternatives without claiming any single disjunct holds. Disjunction elimination checks each branch under only its own alternative and discharges that assumption. Semantic operation facts do not occupy requirement slots.

Boolean denotation and polarity consequences come from the selected operation, never its spelling or a desired callee requirement. Caller operands keep caller operator meaning under substitution. Equality transport and strict/inclusive integer conversions require their checked rules; proof traversal never silently reorders a canonical goal. Comparison-only normalization for crash coverage does not alter the codec's canonical order.

A `PredicateDenotation` step converts one proved proposition to another only when the proof owner's bounded predicate-denotation normalization produces identical results for both under their declared types. Its child checks under the unchanged original premises, and the outer conclusion must equal the exact reconstructed obligation. Normalizing a premise for search therefore requires explicitly converting its original citation. This rule neither substitutes contextual SSA definitions nor proves a proposition just because it has a normal form. Resource exhaustion rejects the conversion.

Constructive [contradiction elimination](../proofs/classicality.md#contradiction-elimination) may convert a proved `Falsehood` to `Falsehood AND goal` and eliminate the conjunction to prove any well-formed goal under the same premises. `Falsehood` must be proved, not inferred from search failure, and its dependency and branch scope stay attached to the conclusion. This closes an impossible arrival without inventing facts on reachable paths or waiving operand formation and access checks.

Beyond Boolean structure, this conversion decides equality and order between two literal fixed integers of the same carrier using the primitive judgment's signed, full-width comparison. True and false relations normalize to `Truth` and `Falsehood`; false is never inferred from search failure. Open integer relations, mathematical arithmetic, IEEE relations, and storage observations stay untouched. This is a bounded trusted conversion, not a new assumption or a claimed general normalization theorem.

`ValueEqualityTransport` carries a nonempty ordered list of proved scalar equations, each oriented from a scalar value identity to its term. Every equation and the transported proposition check under the unchanged original premises. The bounded equality-transport owner applies only those equations to the proposition and desired conclusion, and their Boolean-denotation normal forms must match. Constructor tags, types, and operand order stay intact, and cyclic expansion or resource exhaustion rejects. This is explicit equality reasoning, not permission for the producer to collapse SSA definitions or for proof search to rewrite ambient premise slots. Every cited equation remains a dependency of the proof.
