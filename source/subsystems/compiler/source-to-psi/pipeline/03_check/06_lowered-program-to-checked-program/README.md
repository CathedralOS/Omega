# Checking lowered programs

## Fixed array returns

[Return checking](check_arith.omg) compares the declared array result with the shape of the [lowered value](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md#fixed-array-values). When both shapes are resolved, their element types and counts must agree. For example, forwarding a call that returns `[u8; 2]` as `[u16; 1]` fails type equality even though both occupy two bytes.

## Projected call invalidation

[Call checking](check_calls.omg) can use a [lowered write footprint](../../02_lower/05_prepared-typed-trees-to-lowered-program/README.md) for a matching whole reborrow of the original parameter. The borrow and parent must have exact, unaliased roots. The checker retains only the scalar slots that lowering proved disjoint from all possible writes. Other fields lose their facts.

Unclassified calls and projections keep whole-root invalidation. The ordinary loan, case, invariant and parameter-write checks still apply.
