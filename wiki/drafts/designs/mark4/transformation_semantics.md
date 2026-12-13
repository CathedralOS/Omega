# Transformation semantics

An optimizer proposes a change to a specific input revision. Its owner must determine which relationships survive. Test a local typed edit map against the existing rewrite API before introducing any shared abstraction.

## Minimal protocol

1. Identify all affected instructions, operand roles, nested references, control-flow edges and relevant proof uses. Include uses beyond the block being edited.
2. Check the rewrite's semantic preconditions. Map old occurrences to replacements or identify why each removal is legal.
3. Invalidate dependent conclusions whose premises changed. Recompute the affected judgments, including progress where the change can affect termination. Use full replay as the experimental control.
4. Publish complete updated tables together. On an unsupported optional rewrite, retain the original valid program. On an incomplete mandatory input, return the responsible failure. Simulate a capacity failure after each reservation and check that no partial edit becomes visible.

This is a logical protocol. Measure a compact remap and pre-sized output before considering a full graph copy.

## Deliberately difficult cases

| Edit | Valid control | Mutation that must be caught |
| --- | --- | --- |
| Merge identical additions | Both occurrences retain evidence | Remove only the second occurrence's proof use |
| Move a loop operation | Operands invariant and execution safe even on zero trips | Introduce a trapping operation before its guard or forget a parallel borrow row |
| Delete an unused definition | All operand roles scanned | Keep a live third operand of a fused operation pointing at the deletion |
| Change a branch | Recheck the affected joins and loop progress | Carry forward a range or progress judgment from the old edge |
| Reorder a reduction | Preserve dependency and arithmetic rules | Reassociate operations whose failure or rounding behavior changes |

A clean run that declines every optimization tells us little. Require a committed legal edit, a declined illegal edit, an unchanged negative diagnosis and a later consumer using the result. Have a reviewer derive expected coordinates without calling the edit helper.
