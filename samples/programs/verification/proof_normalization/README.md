# Checking affine goals in Omega

[check.omg](check.omg) proves that 2 × (input + 1) equals
input + input + 2 and that the result is at least input, for every
natural input. The [affine library](../../../../source/library/core/proof/affine.omg)
represents the two sides with explicit expression trees. Call `equal`
or `less_equal` directly, or supply a relation to `auto`.

```omega
|affine|::auto(|affine|::Relation::Equal, factored(), expanded(), input);
```

The library computes a coefficient and offset for each expression.
The theorem `sound` proves by induction that evaluating the original
tree gives coefficient × input + offset. Equality requires matching both
components. For an upper bound, the coefficient and offset on the left
must each be at most their counterpart on the right. A reverse relation
swaps the two sides before checking the enclosed relation.

These are proof-only calls. The caller supplies the goal explicitly.
The library traverses the relation and expressions structurally. It has
no access to the surrounding proof context and performs no general
search over lemmas. It supports one natural variable, natural constants,
addition and scaling by a natural coefficient. Subtraction, signed
coefficients and products of variables are outside this fragment.

Run from the repository root with the current compiler on PATH.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 120 omega --check --verify samples/programs/verification/proof_normalization/check.omg </dev/null
```

For negative checks, make separate copies of the sample and change one
thing in each. Each check should fail at the affected proof.

* Replace `constant(double())` in `expanded` with `constant(single())`.
* In `automatic_order`, exchange the two expression arguments to `auto`.
* In `reverse_order`, replace the reverse relation with plain `AtMost`.
