# Adding real numbers given by rational functions

A sequence can approximate a real at a requested precision without
storing a decimal expansion. A regular sequence has positive denominators
and its samples at positive indices m and n differ by at most 1/m + 1/n.

Adding at the same index could double that error. The
[addition library](../../../../source/library/core/math/real_addition.omg)
instead samples both functions at 2n. At indices m and n each input
contributes at most 1/(2m) + 1/(2n), so their sum meets the original
regularity condition. The sum of the signed rationals uses their product
denominator. Swapping the inputs yields the same rational at each index.

Two representatives of the same real obey the distance bound 4/n.
The pointwise theorem `related` takes the two input bounds at 2n and
gives the output bound at n. Interpret these fractions at positive n.
The zero index is used only for denominator validity and the
division-free form of the bound.

The input to `sum` is a pair of functions from natural indices to rationals.
The construction takes evidence of positivity and regularity and projects
the resulting sequence into `Real`. [A caller with two opaque values](real.omg)
can instead use `|real|::add(left, right)`. The quotient lift uses the stored
conditions and proves congruence for both inputs. This replaces the old
bodyless `Real::add` declaration.

Run the proof-only consumer from the repository root.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 850 omega --check --verify samples/programs/verification/real_addition/addition.omg </dev/null
timeout 200 omega --check --verify samples/programs/verification/real_addition/real.omg </dev/null
```

As a negative check in a copy of the library, change just the right
operand in `at` to read `pair.left` as well. The commutativity proof
must fail because the computed sample now ignores the right input.

## Packed sequences

[The packed consumer](packed.omg) accepts two sequences whose state types
and sampling machines can differ. In a contract, `added(pair)` fixes the
two inputs and leaves the index open. The resulting rational function
fits the state type of `source`. The proof of `packed_valid` checks
positivity and regularity for this specific sequence. `packed_related`
checks the distance bound at each index under replacement of both inputs.

`packed_sum` projects a caller-supplied sequence only when the caller proves
it is exactly `source(added(pair))`. The quotient operation constructs
the sequence internally and needs no output argument.

```sh
timeout 180 omega --check --verify samples/programs/verification/real_addition/packed.omg </dev/null
```

For a negative check, change only the last call to
`|sums|::packed_sum(pair, pair.left)`. The proof for `output` cannot
justify projecting the left operand.

## Subtraction

[The difference example](difference.omg) calls `|real|::subtract(left, right)`.
Negation swaps the positive and negative coordinates of each numerator.
This exchanges the two directed differences in the rational distance
and leaves their sum unchanged. It also keeps each denominator, so
`|real|::negate` can sample at the original index. Subtraction adds this
negated value using the same precision rule as addition.

```sh
timeout 200 omega --check --verify samples/programs/verification/real_addition/difference.omg </dev/null
```

In a copy of the library, change only `pos: value.num.neg` in `negative`
to `pos: |nat|::add(value.num.neg, value.num.neg)`. The proof of `negative_within` must fail.

## Commutativity on representatives

[The commutativity example](commutativity.omg) proves equality in `Real`
after projecting the two sums. The inputs can be any two regular sequences.
At each positive index their sums have equal rational samples, so they
meet the convergence bound. The proof then applies quotient soundness.
The theorem takes representatives. It does not extract representatives
from opaque values of type `Real`.

```sh
timeout 240 omega --check --verify samples/programs/verification/real_addition/commutativity.omg </dev/null
```
