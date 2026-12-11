# Required automatic discharge

Ratified 2026-11-10. Because Omega rejects any unproved obligation, what a
checker proves unaided determines which programs compile. The spec already
defined valid proofs (kernel-checked proof evidence records) and search budgets, but not
the minimum set of proofs every checker must find automatically — meaning two
valid checkers could disagree on the same program. The spec now fixes a floor
every checker must discharge on its own:

```omega
machine get(items: @[u8], index: u64, limit: u64) -> u8
requires index < limit
requires limit <= items.length
{
    items[index]         // order reasoning: index < limit <= items.length
}

machine area(count: u32, size: u32) -> u32
requires count <= 1000
requires size <= 1000
{
    count * size         // range propagation: at most 1,000,000
}

machine halves(lower: u64, upper: u64, total: u64) -> bool
requires 2 * lower <= total
requires total <= 2 * upper
{
    lower <= upper       // true, but outside the floor: cite a lemma
}
```

The specification lives in
[required automatic discharge](../../spec/proofs/contracts.md#required-automatic-discharge),
tracked under `REQUIRED-AUTOMATIC-DISCHARGE` in [TASKS.md](../../../TASKS.md).
Delete this note once implementation and acceptance finish.

## Decisions

1. Define the floor by what follows from the premises in scope, not by a search
   algorithm or theory name.
2. Include complete order reasoning: comparisons between subjects, literals, and
   subject-plus-literal terms across any chain of transitivity, equality
   substitution, and `<` / `<=` steps.
3. Include single-pass range propagation in definition order across add,
   subtract, multiply, divide, remainder, shift, and cast, discharging
   representability and nonzero-divisor goals.
4. Include case splits on relevant disjunctive premises up to 64 arm
   combinations per obligation.
5. Run the floor outside the proof-work search budget; both parts take
   polynomial time in machine body size.
6. Produce existing kernel proof evidence records for every floor proof, adding no new
   proof evidence rule.
7. Report three outcomes: accepted; "does not follow from the premises in scope"
   with a counterexample assignment (for order goals); and not established (for
   everything else).
8. Allow checkers to prove more than the floor. `omega --check --floor-only`
   restricts checking to the floor and lists obligations that needed extra help.

## Why this fragment

Existing proof evidence rules already implement order reasoning and range
propagation: `IntegerStrictOrderTransitivity`, `IntegerOrderSubstitution`,
`IntegerMathOrderTranslation`, `IntegerOrderDiscreteness`,
`IntegerCarrierBound`, and their neighbors cover order reasoning, while
`IntegerAffineBound` covers range propagation. Taking their closure needs no
kernel changes and matches what source code already relies on.

The self-hosted checker works the same way: `source/psi/checking/facts.omg`
tracks linear integer comparisons as difference facts and bounds other terms by
value intervals, while `arithmetic.omg` propagates intervals through operations.
Both checkers already use these two mechanisms with slightly different reach;
this decision aligns them.

Full linear integer arithmetic was the alternative, but it misses nonlinear
products like `count * size` and needs linear combination and rounding steps
(`2 * lower <= total` and `total <= 2 * upper` implying `lower <= upper`) that no kernel rule currently
expresses.

## Work

1. Audit that every floor derivation has a proof evidence record under existing rules,
   including literal-offset atoms and mixed-type comparisons. Close any gap by
   adding a rule rather than shrinking the floor.
2. Make the Rust checker complete for order reasoning and report counterexample
   assignments on definite rejections.
3. Bring the self-hosted checker in `source/psi/checking` up to the same floor.
   Because it uses difference facts and intervals without naming integer
   proof evidence rules, verify its coverage against the corpus below.
4. Add `--floor-only`.
5. Add the shared acceptance corpus below.

## Acceptance

- A must-accept corpus passes on both checkers in native and interpreted tests
  with no cited lemmas: transitivity chains of length 2, 8, and 64; equality
  substitution through a projection; `left < right` used as `left + 1 <= right`; mixed signed
  and unsigned subjects; add, subtract, multiply, shift, and cast
  representability from operand ranges; nonzero divisor from a range; and case
  splits over two-arm and three-arm premises.
- A must-reject corpus fails on both checkers with "does not follow" and a
  counterexample: a missing middle link, a strict bound needed where only a
  non-strict one holds, and an index checked against the wrong length.
- A beyond-the-floor corpus (including `halves` above) reports not established
  under `--floor-only` on both checkers.
- `source/library/core`, `source/library/system`, `source/psi`, and
  `source/omega` pass `--check --floor-only`, or cite a lemma for each reported
  obligation.
- Floor obligations pass with `builder.proof.index_expansion_terms` set to 1.

## Left out

General linear combinations and window instantiation. Either can join the floor
later once real obligations need it and kernel proof evidence records exist.
