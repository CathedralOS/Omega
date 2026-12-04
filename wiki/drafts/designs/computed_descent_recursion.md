# Computed descent recursion

Status: built on 2026-11-27 in the three steps below (#6331, #6340, #6343, and
the step 3 PR). Remaining work is listed at the end.

## What the spec asks

[Computed recursive arguments in proofs](../../spec/language/termination.md#computed-recursive-arguments-in-proofs):
a proof-only machine with `terminates by` that calls itself at a computed
natural must prove strict descent `next < a` in the chosen order at each call
(#6267 checks this). Lowering must preserve the recursive equations for all
allowed inputs. It may use the order's accessibility proof or a private step
counter. With a counter, it still checks the written descent and proves the
counter is large enough on every reachable call. The machine's equations and
laws then hold no matter which sufficient bound was used.

This design uses the step counter. The kernel has no accessibility predicate,
and adding an indexed inductive with proof-relevant arguments would embed
proofs in definitions—which stage 05 builds before stage 06 proves anything.

## Today

Stage 05's `by_fuel` defines a machine `f(x̄)` with ranked parameter `x_r` as
`F(x_r, x̄)`, where `F` recurses on fuel `k`:

```
F(0,   x̄) = B[call(ē) := d]            d: a fixed value of the result
F(S k, x̄) = B[call(ē) := F(k, ē)]
```

`B` is the body. Laws about `f` are proved for every `k` by induction. That is
sound, but nothing proves `F(k, ē) = f(ē)` at a call, so laws cannot use the
source equation `f(x̄) = B[call(ē) := f(ē)]`. Proving it for `F` requires
inspecting `B`: at fuel zero calls return `d`, and only the branch descent
facts inside `B` show those calls unreachable.

## The elaboration

Guard each unit of fuel so extra fuel is burned by doing nothing:

```
G(0,   x̄) = B[call(ē) := d]
G(S k, x̄) = case x_r ∸ k of
              0   -> G(k, x̄)                 x_r <= k: more fuel than needed
              S _ -> B[call(ē) := G(k, ē)]
f(x̄)      = G(x_r, x̄)
```

`∸` is the order's truncated subtraction (`natural_order`, core's
`saturating_sub`). The guard is its own case definition over the guard value
and the fuel case's variables, like any dispatch on a computed value: stage
06's normal form reduces it once the guard is a constructor and leaves it
folded otherwise. Stage 06 proves a law on fuel by splitting each successor
case on the guard: at `0` the goal is the law at one less fuel with the same
arguments; otherwise the body's script runs unchanged.

### Bound: the counter suffices

```
Bound_f(k, x̄):  x_r ∸ k = 0  ->  G(k, x̄) = G(x_r, x̄)
```

Induction on `k` proves this without looking at `B`:

- `k = 0`: `x_r ∸ 0` reduces to `x_r`, so `x_r = 0` and both sides are
  `G(0, x̄)`.
- `k = S k'`, split on `x_r ∸ k'` keeping the equation:
  - `0`: the guard steps to `G(k', x̄)`, and the induction hypothesis at `k'`
    (whose premise is this branch's equation) closes the goal.
  - `S w`: then `k' < x_r` (core's `lt_of_sub_pos(k', x_r, w)` gives
    `S k' ∸ x_r = 0`), and the premise says `x_r ∸ S k' = 0`, so antisymmetry
    yields `x_r = S k'`. Rewriting the right side's fuel unfolds `G(S k', x̄)`,
    whose guard equation `x_r ∸ k' = S w` reduces it to the body—matching the
    left side.

(`add` recurses on its first argument, so `x_r = add(k', S 0)` from
`sub_eq_add` would not reduce to `S k'`; antisymmetry avoids `add`.)

Core combines these two steps into `succ_of_sub_between(a, k, w)`: `a ∸ k = S w`
and `a ∸ S k = 0` yield `a = S k`, proved from `lt_of_sub_pos` and `le_antisymm`.

Stage 05 emits `Bound` for each fueled machine with this script
(`LawProof::Cases` on the bound, `LawSplit` on the guard, a `Hypothesis`
citation, and a `Statement` citation of `succ_of_sub_between`). Stage 06 checks
it like any law. The compiler matches the lemma by its exact statement over the
recognized order, just like `saturating_sub`; if a program's naturals lack it,
compilation fails as unsupported and names the missing lemma. This is the
"proved once" part: core (or the program's copy) proves the order lemma once,
and every machine's `Bound` reuses it.

Because no source call names it, it lives in core vocabulary row
`NaturalFuelBound`: stage 02 loads its body whenever naturals are used, and
stage 05 reads it from the program's copy of core naturals.

Together with each call's descent, `Bound` proves the counter suffices on every
reachable call: a call at `ē` inside `G(S k', x̄)` with `x_r ∸ k' ≠ 0` and
`ē_r < x_r` satisfies `ē_r ∸ k' = 0` (via `le_of_succ_le` from `S ē_r ∸ x_r = 0`
and `x_r = S k'`), so `G(k', ē) = f(ē)`.

### Equation: what laws use

```
Equation_f(x̄):  premises(x̄)  ->  f(x̄) = B[call(ē) := f(ē)]
```

Stage 05 emits this per machine (`Converter::equation`), spelling `f(ē)` as
`G(ē_r, ē)` (what `f` unfolds to). The right side re-reads the body with each
call using its own ranked argument. The script follows `B`'s dispatches by
cases on `x_r` (`LawProof::Cases`), and each recursive call cites:

- At `x_r = 0`: `not_succ_le_zero(e_r)`. Its premise is the descent
  `S e_r ∸ 0 = 0` and its conclusion is `S 0 = 0`, showing the call
  unreachable.
- At `x_r = S p`: split first on guard `S p ∸ p`. Zero is absurd by
  `not_succ_le_self(p)`. The successor runs the body, where each call cites
  `le_of_succ_le_succ(e_r, p)` (turning descent `S e_r ∸ S p = 0` into
  `e_r ∸ p = 0`) and `Bound_f(p, ē)`.

A dispatch on `x_r` itself is already settled in each case, so only the active
arm is read. All three lemmas live in core (`nat.omg`) and are recognized and
loaded like `succ_of_sub_between` (rows `NaturalFuelGuard`,
`NaturalFuelExhausted`, `NaturalFuelStep`). Body terms here need not re-prove
their premises; those calls already proved them when the definition was read.

Any law calling `f` (as a citation or inside a fueled function) cites
`Equation_f` at the call's arguments with the call's premises.

### Laws

- A law about `f` holding for every bound keeps its proof: induction on fuel
  with a guard split in each successor case, whose `0` branch is the hypothesis
  at the same arguments (stage 06's `Split::Fuel`).
- A law calling `f` cites `Equation_f` to rewrite `f(x̄)` to its body under
  the law's premises.
- A law whose equalities do not name its own result and that cites itself at a
  computed natural (`Converter::within`) lowers into two laws. The first proves
  the law for every `k` with `x_r ∸ k = 0` over `k` and the parameters, by
  induction on `k` (`LawProof::Cases`, no stage 06 change):
  - At `k = 0`, each self-citation is unreachable: `not_lt_of_le_zero(e_r,
    x_r)` takes `x_r ∸ 0 = 0` and the call's descent `S e_r ∸ x_r = 0` to
    `S 0 = 0`.
  - At `S k'`, split on guard `x_r ∸ k'`. Zero closes via the hypothesis at the
    same arguments. `S w` runs the body script, where each self-citation cites
    `le_of_lt_of_sub_between(e_r, x_r, k', w)` to get `e_r ∸ k' = 0`, then the
    hypothesis at the call's arguments.

  The outer law cites the first at `k = x_r` via `sub_self(x_r)`. Core provides
  both lemmas (rows `NaturalFuelInductionExhausted`,
  `NaturalFuelInductionStep`, and `NaturalSubSelf`). Because those lemmas
  require the call's descent as a premise, a non-descending self-citation
  leaves the induction unproved.

## Steps

1. Land the guard and `Split::Fuel` first so existing fueled laws still pass,
   then `Bound`. Fixtures: repeated-subtraction `mod` passes with `Bound`; a
   `Nat` copy missing `succ_of_sub_between` is refused for the missing lemma.
2. Add `Equation_f` and law citations. Fixtures:
   `computed_descent/pass/mod_steps_down_by_its_divisor` proves
   `mod(a, b) = mod(a ∸ b, b)` for `1 <= b <= a` by citing `mod(a, b)`; its
   twin `fail/mod_step_without_its_dividend_bound` drops `b <= a` and fails.
3. Support laws recursing at computed arguments. Fixtures:
   `computed_descent/pass/two_modulos_agree` proves repeated-subtraction `mod`
   agrees with a parameter-swapped copy by citing itself at
   `saturating_sub(a, b)`. Its twin
   `fail/modulos_agree_at_an_unchanged_dividend` cites itself at `a` and fails
   at that citation. Each induction lemma takes the call's descent
   `S e ∸ x_r = 0` as a premise, and the citation carries the call's source
   span, so stage 06 reports an unproved premise as that call's descent ahead
   of any downstream citation.

## Still owed

- The reconstruction law for repeated-subtraction `div` and `mod` needs
  `a = add(b, a ∸ b)` for `b <= a`, which core does not yet declare. The
  fixture proves agreement of two definitions instead, needing only equations
  and induction.
