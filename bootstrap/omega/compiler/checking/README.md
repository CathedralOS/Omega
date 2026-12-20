# Checking Omega programs

[Compiler map](../README.md) · [Name resolution](../resolution/) · [Alpha emission](../alpha/)

[OmegaScalarCompiler](../scalar_compilation.epsilon) records checked facts before emission. Follow the question the checker needs to answer.

| Question | Start here |
| --- | --- |
| Which calls and effects are permitted? | [Calls](calls/ordinary_calls.epsilon) and [effects](calls/call_effects.epsilon) |
| What must hold on entry or return? | [Entry requirements](contracts/entry_bounds.epsilon), [scalar difference constraints](contracts/diff_normalizer.epsilon) and [result contracts](contracts/result_contracts.epsilon) |
| Which values does this branch allow? | [Branch facts](bounds/branch_facts.epsilon) and [guards](bounds/guard_comparisons.epsilon) |
| Can this integer operation be represented? | [Arithmetic](arithmetic/exact_arithmetic.epsilon) and [policies](arithmetic/policy_operators.epsilon) |
| Which cases and fields does a pattern bind? | [Case matches](patterns/case_matches.epsilon) and [record patterns](patterns/record_patterns.epsilon) |
| Which storage can be read or changed? | [Stores](storage/stores.epsilon), [slices](storage/shared_slices.epsilon) and [loans](storage/terminal_loans.epsilon) |

### Scalar difference constraints

[Call checking](contracts/entry_bounds.epsilon) asks the
[normalizer](contracts/diff_normalizer.epsilon) about scalar orders, offsets,
constant differences and intervals. Each query uses immutable, unprojected
cells of one integer type and a zero node for constants. For example,
`first <= middle + 2`, `middle + 3 <= next` and `next <= last + 1` imply
`first <= last`. Checked arithmetic must already be exact. A subtraction
contract also needs independent evidence that the unsigned result cannot
underflow.

The graph lives for one query. Entry requirements belong to the current
state, including on loop iterations. Only the current branch outcomes and
enclosing matches supply additional edges. Unsupported facts add no edges.
The search allows 128 nodes and 512 edges, and keeps finite weights and
distances within ±1,073,741,823. Capacity exhaustion, an unrepresentable
relaxation or a reachable negative cycle stops the proof.

Run the [Alpha cases](../../../../tests/bootstrap/independent/cases/diff_normalizer/cases.tsv)
with a native constructor and a new output directory.

```sh
python3 tests/bootstrap/independent/cases/compiler_cases.py \
  tests/bootstrap/independent/cases/diff_normalizer "$constructor" "$output" --seconds 15
```
