# Exploring matching-logic proof interchange

Background notes on matching logic and how to evaluate it. This proposes no
integration, kernel replacement, or experiment; delete it once a concrete design
replaces it or it stops being useful. Related specs:
[proof contracts](../../spec/proofs/contracts.md) and
[fact validity](../../spec/terminal-psi/fact_validity.md).

## Motivation

An independent proof backend could cross-check Omega obligations or import
external proofs. Matching logic is one candidate, not an automatic reduction in
trusted code: compare the whole current stack against the candidate's
translation, theory, checker, and soundness bridge combined — checker LOC alone
is not the real trust or cost measure.

Chen and Rosu's [2026 paper](https://arxiv.org/abs/2608.13306v1) proves global
completeness for one-sorted finitary basic matching logic without fixpoints.
Adding least fixpoints makes validity non-recursively-enumerable, so no sound
enumerable calculus can be complete for all validities — though sound checking
of finite certificates in an incomplete fragment still works. Their many-sorted
counterexample targets that specific calculus and does not rule out all
fixpoint-free many-sorted calculi. Omega's nominal declaration IDs are unrelated
to the paper's hybrid-model nominals.

## Possible bounded comparison

A useful test needs one vertical slice with scalar propositions, equality,
quantification, a Terminal state transition, and a reconstructed refinement
obligation. The verifier must derive both theory and goal from canonical
subjects so no producer can substitute a weaker goal.

Measure checker, translation, and theory sizes; certificate size and check time;
and every imported rule, assumption, or trusted bridge across identical pinned
positive and negative cases. Keep all-model consequence, intended-model truth,
and operational refinement distinct.

Then examine:

- **Classical vs. constructive rules:** never smuggle classical axioms into a
  constructive foundation under the label of translation.
- **Inductive base/step/decrease certificates:** check one inductive type's
  finite certificate against its intended model; general least-fixpoint search
  is unnecessary.
- **Typed-to-one-sorted encoding** of `Nat`, `Int`, `address`, slices, and a
  user sum — covering sort membership, definedness, junk models, revisions,
  borrows, and multiplicity (drafted in
  [matching_logic_sort_encoding.md](matching_logic_sort_encoding.md)).
- **External arithmetic proof import** with exact axiom closure and checked
  proof translation (expressibility alone is not enough). Pinned in
  `omega-rust/psi/compilation/representations/terminal-psi/codec/tests/arithmetic_import.rs`:
  a producer signature declares `Nat`, `zero`, `succ`, `add`, and recursion
  axioms `addZero`/`addSucc`; the proof derives `add n (succ zero) = succ n`
  via `subst`; and decoding re-verifies with `certificate_assumption_closure`
  matching those exact six rows (a direct-axiom variant confirms unused `succ`
  and `addSucc` stay out of the closure). `theorem_certificate.rs` exercises the
  inductive base/step certificate on the same bridge (`indexCorrect`, proved by
  `iindW`). `the_imported_arithmetic_derivation_has_a_measured_size_and_step_cost`
  pins the cost: 716 wire bytes and 6 conversion steps (5 fails with
  `StepCeiling`; 6 passes).

Every benchmark record keeps the logical fragment, rule/semantics versions,
exact subject, target capsule, observation profile, bridge graph, and
assumptions. Citing the paper's completeness theorem proves nothing about Omega.

### Measured record

`run_metrics.py` emitted the versioned comparison record (schema
`omega-matching-logic-comparison/1`). That Python script was removed, with its
cases and outputs kept at
[`tools/matching-logic-metrics`](https://github.com/CathedralOS/Omega/tree/5ccde07d45af24d039931579f64a85bc1242501b/tools/matching-logic-metrics).
At `649d7ca380`, the current stack measured: admission kernel 26,461 non-test
LOC across 48 files; certificate translation 5,251 LOC; trusted derivation for
uncovered legs 5,566 LOC; and 62 named rules (23 `ProofRule` variants, 23
`AcceptedProofRule` families, 4 `PrimitiveJudgment` values, 2 obligation
classes, 3 evidence routes, 3 accepted-fact routes, 4 classicality
foundations). Median `compile` time across 20 pinned positive/negative pairs
(44 cases: 20 accept, 24 reject; 3 exclusions in `pinned_cases.json` needing
reviewed bindings or exceeding dev-host budget) was ~16 ms on a Linux x86-64
dev host. Per-obligation certificate counts and bytes were `unavailable` at that
revision (the harness captures `OMEGA_PROOF_MEASUREMENTS` once available), and
`route.matching_logic_encoding` stays `pending` until the bounded slice exists.

## Possible outcomes and alternatives

A completed comparison could motivate an untrusted proof producer, an
independent cross-checker, or a proof importer. A checked proof translated by
trusted code still trusts the translator; importing a bare statement trusts a
foreign theorem. Neither is independently verified translation.

Keeping the current kernel is the right call unless an alternative cuts total
audit cost or adds real capability. Replacing the kernel requires a full
proposal and an end-to-end soundness bridge, not just a smaller pattern checker.
Encoding semantics as axioms moves trust rather than removing it, failed proof
search never proves falsity, and no completeness guarantee is implied.
