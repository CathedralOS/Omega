# Identity and correspondence

[Architecture](architecture.md) assigns identity to the stage that first resolves the subject. A local dense index is useful within one frozen table. Slot 42 from a second module, a later revision or a rebuilt graph carries no implied relationship to the first.

## Minimum identity for the experiment

| Subject | Distinctions to preserve |
| --- | --- |
| Imported declaration | Package and module owner, lexical scope, declaration, applicable instantiation |
| Formal and actual | Declaring signature, formal position and actual value at this call occurrence |
| Storage | Root, field or payload projection, relevant version and lifetime |
| Proof use | Obligation occurrence, subject, assumptions, applicable control-flow region |
| Native operand | Operation occurrence, operand role, exact typed literal or defining occurrence |

Try typed local indices under one owner first. Cross-owner transfer must resolve the destination explicitly. For a hash hit, compare the complete key. Make capacity exhaustion distinguishable from a missing declaration and from a declaration with no clauses. Preserve diagnostic locations independently of semantic equality.

## Example with two additions

Suppose the checker records separate obligations for two occurrences of the same addition. Combining their arithmetic may be legal. The output still needs to account for both uses. The following example describes a review record, not a wire encoding.

| Input occurrence | Output computation | Evidence to check |
| --- | --- | --- |
| Add 17 at call A | Add 9 | Operands, arithmetic mode and validity on A's path |
| Add 23 at call B | Add 9 | Same checks on B's path, including availability |

If B's premise holds only after a guard, placing Add 9 before the guard may introduce a failure on another path. Matching result values on successful executions cannot settle that question. Keep separate computations if legality is unresolved.

Test a many-to-one merge and a one-to-many split. Reuse slot numbers after rebuilding, swap two identical-looking formals from different owners and substitute an equal-width literal. An independent observer should identify the first changed subject even when total row counts and instruction costs match.
