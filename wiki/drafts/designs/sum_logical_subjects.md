# Sum inputs in logical contracts

On 2026-11-27, the owners ruled that a sum input to a logical contract is a
single mathematical value of its checked inductive type — not a flattened tuple
of case Booleans and payload scalars. A contract can test the active case, read
payload fields when that case is known, compare whole sums with `==` and
`|proof|::Identity`, and pass the sum to mathematical definitions. The same rule
applies to both non-recursive and recursive sums
([Ruling](../../spec/proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use)).

This draft plans the implementation; it is not specification.

## What exists

- **Theorem contracts are scalar.** `terminal_psi::TheoremContract` stores one
  `ValueDeclaration` per subject. `terminal_semantics::theorems::data_subjects`
  flattens record inputs into one subject per scalar leaf, and that flattening
  stays unchanged.
- **Denotation is scalar.** `proof_admission::denote_bounded_implication_type`
  binds each subject as a scalar value and denotes `Proposition`s over
  `ScalarTerm`s.
- **Proofs are scalar.** The bounded prover builds `ProofNode` proof evidence records for
  scalar and propositional logic, with no rule to eliminate an inductive value.
- **Mathematical data already elaborates.** Stage 05's mathematical signature
  (`read/signature.rs`) elaborates source sums into the kernel's `PlainData`,
  producing canonical trees, case definitions, and an induction principle. It
  also reads laws over those types, stage 06 proves them from citations, and
  `inductive.rs` validates the block in the kernel.

## Plan

Land one PR per step. Pair every positive test with a negative twin, and refuse
every unsupported shape by name.

1. **Contract shape.** Add data subjects to `TheoremContract`, each carrying a
   place and sum type. Clauses reference them like record formals:
   `StructuralCaseMembership` for case tests, a `Case(case_id), Field(field_id)` path for
   payload reads, and an identity clause for whole-sum comparisons. Update the
   wire codec and format marker together. Validation refuses data subjects by
   name until step 2 denotes them.
2. **Denotation.** For each data subject, elaborate its sum declaration into
   `PlainData` declarations in the contract's signature and bind the subject at
   that type. Denote case tests and guarded payload reads via the recursor, and
   denote `==` as kernel identity. Include the declaration in the proof-type key
   so contracts over different sums never share a proof type.
3. **Stage 05.** Elaborate sum formals on theorem aliases and cited machines as
   data subjects while keeping record inputs flattened.
4. **Citation.** A cited machine with a sum formal exposes its contract over the
   same data subject. When an implication needs a case split, the prover derives
   `subject in Choice::First || subject in Choice::Second || ...` (listing each case once) using
   `StructuralCaseExhaustion`. The kernel derives that rule by induction over
   the sum: the motive is the disjunction of case tests, and each branch reduces
   its own test to `0 = 0`. Allow this rule only on a theorem's sum input where
   the declaration is bound, and keep requiring cited machines to return without
   running code. A machine's own `requires` and `ensures` can state the split
   too: stage 05 names the case of each whole structural formal its clauses
   test, and the checker reads the test through that entry name.
5. **Application.** At each law application, build the argument using the
   constructor for the case known on that edge applied to the reaching payload
   values, reducing the premise to scalar propositions on those values. Refuse
   applications whose active case is unknown on that edge by name. Because
   recursive sums have no runtime layout, only mathematical bodies can apply
   laws to them.

## Risks

- The case-analysis rule adds new proof vocabulary (proof-system marker 10).
  The kernel derives every use from the recursor rather than taking an axiom.
- Step 1 bumps the wire format marker, so committed `.psi` fixtures using the
  old marker need regeneration.
- Whole-sum identity is strictly a logical proposition in the contract; it does
  not justify substituting structural comparisons on sums containing IEEE float
  payloads ([contracts](../../spec/proofs/contracts.md)).
