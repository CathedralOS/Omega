The consumer imports only the dependency's `units` module. `Distance::add`
is declared in that dependency's package root, while `Span::add` is declared
beside the domains. `Offset::add` belongs to a third, unimported `operations`
module. All three operators must be discovered through their exact domain
families across the package's complete declaration set.

The three lexical `raw_sum` helpers deliberately differ. The root operator
returns 7; the domain-module operator returns 21; the unimported-module
operator returns 33. Moving semantic association into the domain must not
change which helper the body calls.

The customer also adds two stamped tickets. The operator in `operations`
reads a field, establishes `Stamped` on a fresh ticket, writes a field, and
returns its value. The CLI test restricts each permission in turn and checks
that the refusal names this operator. Removing `public` from `Distance::add`
produces a separate refusal at the caller’s `+`. [CLI test](../../../../../../../application/tests/language/conformances/qualified_operator_home.rs)
