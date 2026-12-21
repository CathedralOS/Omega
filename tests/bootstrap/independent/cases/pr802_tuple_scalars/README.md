# Scalar tuple match patterns

The twins cover two-element scalar tuple matches with unsigned, wide `u64`,
signed negative, and wildcard element patterns. A scalar tuple match without
a wildcard fallback must refuse fail-closed with exit code `2` at the `match`
expression.
