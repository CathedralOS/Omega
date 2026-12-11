# Choosing when to share an intermediate value

A multiply used twice can be computed once or folded into two instructions. The best choice for a second value in the same block can be different. Stage 02 should compare what would actually run, even when all the paths rejoin at a single output.

## Two cases that expose the problem

```text
product = a * b
left    = product + c
right   = product + d
result  = left ^ right
```

At revision `a6f0cbca04e54`, [Rust extraction](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/dp_extract.rs) and the [Omega package](../../../source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph-dp-extract/dp_extract.omg) skip the reuse proposal for one output. For AArch64 with independent inputs, two multiply-adds and an XOR score 7. One multiply, two adds and the XOR score 6. The original code can already be shared. The final profitability check can keep it, so a missed proposal need not change the binary.

Now keep both adds as outputs and add two more.

```text
shifted = x << 3
third   = shifted + e
fourth  = shifted + f
```

| AArch64 choice | Sum of latencies | Instructions | Longest dependency chain |
| --- | ---: | ---: | ---: |
| Fold both | 8 | 4 | 3 |
| Materialize both | 8 | 6 | 4 |
| Materialize only the shift | 9 | 5 | 3 |
| Materialize only the product | 7 | 5 | 4 |

These are model values with no spills or copies. The lowest sum adds an instruction and lengthens the dependency chain. Measure speed separately.

## What the selector can know

The tree pass charges a child once per parent. The second pass speculates that potentially shared children are free. Both can reuse values, and both emit each reachable class once. Neither assumption forces an instruction choice. Walking every alternative can count mutually exclusive uses. Walking only the winning instructions can hide the product inside two fused instructions. Treat possible sharing as a reason to **try** a plan. Charge the actual selected instructions when comparing plans.

## Implementation and evidence

1. Exercise real target rewrites on single-output diamonds, independent outputs and mixed cases. Keep the ordinary tree path cheap.
2. For tiny graphs, enumerate instruction choices independently and charge the union reachable from the outputs. Measure the gap under a fixed objective. Enumerating sharing assumptions alone cannot prove optimality.
3. Compare proposals and the input using the same priorities on complete, legal schedules. Include required copies. Keep local DP costs as estimates. Measure how often changes survive emission.
4. Try independent producer choices with bounded work. Compare to the oracle, measure selector cost and check native output. Increase the search budget only if real graphs justify it.
5. Measure spills and live ranges before adding scheduling machinery. Consider retaining multiple alternatives or exact production search only when the missed opportunities justify the cost. Keep loads, stores, calls, flags and trapping operations behind the existing safety boundaries.

The [self-hosted target-operations pass](../../../source/subsystems/compiler/psi-to-native/pipeline/01_select/02_target-operations-to-target-operations/aegraph_dp.omg) is a distinct implementation. Test what it emits separately. Passing the standalone Omega package tests establishes only package behavior.

Retire this draft when the measured decisions are settled and durable invariants live beside the selector.
