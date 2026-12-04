# Scalar range contract migration

Companion recipe for **CANONICALIZE-SCALAR-RANGE-CONTRACTS**. Commit
`669925b8b9` originally revoked the range suffix without owner approval, but the
owner has since ratified removing it. Earlier migrations still need auditing
because many created named domains where ordinary clauses were intended.

The removed syntax is `T [min..=max]` and `T [min..max]` in scalar type
positions. Replace it with clauses: common fields and guarded case payloads use
data `requires`, machine parameters use `requires`, results use `ensures`, and
locals keep facts from their initializers, guards, and calls. `T in Domain` is
not general range syntax; use it only when that named domain is itself part of
the API.

Delete this recipe once every prior migration is audited, all source uses
clauses, and the old parser and AST path are deleted.

## Decision table by position

| Old spelling | New spelling | When |
|---|---|---|
| `-> T [lo..=hi]` | `-> T` + `ensures result >= lo && result <= hi` | Result bounds are postconditions. Use `-> T in D` only when the API genuinely needs that named domain. |
| returned conversion `value as T [lo..=hi]` | bare Exact cast plus the function's `ensures` | Keep the output predicate separate from the cast's representability and value checks. |
| machine parameter `x: T [lo..=hi]` | `x: T` + `requires x >= lo && x <= hi` | Callers prove preconditions; ranges are not part of parameter type identity. |
| common field `f: T [lo..=hi]` | `f: T` plus data `requires f >= lo && f <= hi` | The bound belongs to the record's default domain. |
| case payload `case X(v: T [lo..=hi])` | `case X(v: T)` plus a guarded data `requires` clause | The bound applies only when that case is active. |
| local `let v: T [lo..=hi] = source` | `let v: T = source` | The initializer must already prove the bound (via its contract or a checked guard); a type annotation cannot assert it. |
| `T [lo..hi]` (exclusive) | `value >= lo && value < hi` | Write in the owning `requires`/`ensures` clause. |
| parameter `x: T [0..=self.n]` | `x: T` + `requires x <= self.n` | Runtime-dependent endpoints are ordinary preconditions. |
| generic range shell used to infer `N` | explicit binder/equation, or an intentional indexed domain | Anonymous range clauses are not type identity. Pass `N` explicitly if no declaration structure fixes it. |

## Positions that reject instead of migrating

Layout-determining positions — array extents, `const` values, specialization
keys — need static constants. A runtime range clause never makes its endpoint
static or sizes storage to its maximum.

## Procedure per file

1. Search the file for `T [` … `..=` / `..` brackets in type positions
   (`param:`, `->`, `field:`, `local:`). Leave `for` / loop ranges and slice
   indices alone — those are expressions, not range suffixes.
2. Identify the position (common field, case payload, parameter, result, local,
   generic shell, or static/layout use) and apply the table above.
3. Delete migration-generated interval domains unless another caller actually
   needs their nominal identity or establishment path. Matching predicates alone
   do not justify a named domain.
4. Recheck the package with `mbx run -p omega -- --check <root.omg>`, and run
   `mbx xtask sample-gate --filter <sample_path>` for samples with a runtime
   oracle.
5. Delete the compiler path last (parser, `TypeConstraintNode::Range`,
   range-shell generic matching, and range diagnostics) only after no source
   uses the suffix.

## History

The per-customer audit log (inventories, original declarations, replacements,
and runs) lives in
[this file at `3b24dc9383`](https://github.com/CathedralOS/Omega/blob/3b24dc9383e37416021ff19b350869a147c57432/wiki/drafts/designs/range_suffix_migration.md#scale-and-ordering).
Many fixtures it cites lived under `tests/omega/`, deleted on 2026-11-13
([tests/README.md](../../../tests/README.md)). Its counts include unaudited
rewrites and do not prove completion.
