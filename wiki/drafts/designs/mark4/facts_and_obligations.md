# Facts and obligations

[Mark IV](README.md) separates the question “Which checks are required?” from “Did the checker establish them?” Losing an obligation before the checker sees it can leave a perfect pass rate.

## Worked example

Use an imported helper over unsigned integers with this illustrative contract.

```text
next(value)
    requires value < 100
    ensures result <= 100
    returns value + 1
```

A reviewer writes the expected outcomes from the authored declaration and the governing spec before seeing compiler traces.

| Caller | Expected result | What the case tests |
| --- | --- | --- |
| Call with 99 | Accept and return 100 | Valid boundary |
| Call with 100 | Reject at the precondition | Omitted caller obligation |
| Pass the result of a valid call to a consumer requiring at most 100 | Accept | Guarantee reaches the consumer |
| Require the result to be strictly below 100 for input 99 | Reject | A stronger conclusion cannot be invented |

Use a separate parameterized caller to isolate reliance on the guarantee. Check which premises the compiler used. Constant evaluation or inlining may independently establish the result and mask a broken summary.

## What to account for

1. Derive the expected subject, clause and call occurrence independently. A fixture author can do this by hand for the initial slice.
2. Compare expected occurrences against the prepared and lowered subjects. Report missing, duplicated and misbound clauses separately.
3. For each emitted obligation inspect the judgment, assumptions, control-flow scope and applicable versions. A missing judgment cannot establish acceptance.
4. After a change distinguish retained judgments, justified transfers, fresh checks and justified retirement. Report unexplained omissions even if the aggregate totals balance.

At a join, keep only conclusions justified on every incoming route or preserve the conditions that distinguish routes. A write to one field invalidates dependent whole-value facts. Keep sibling facts only when disjointness is established. Repeat with a possible alias and a call that can change the backing storage.

Independent expectations are scoped to enumerated cases. Even exhaustive accounting of those cases cannot prove universal source coverage.
