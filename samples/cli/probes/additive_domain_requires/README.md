# Additive Domain Requires

Depend-free compile-scope probe: domain-constrained operator meanings —
the first sample where `+` selection is gated by a domain.

- `Quantity::Additive` is a domain over the carrier `value` requiring
  `value >= 0`; `Quantity { value: 3 } as +Quantity::Additive`
  establishes the domain for the literal.
- `machine + Quantity::Additive::add` implements `+` for operands whose
  types carry `Quantity::Additive`: operator selection reads the
  operands' declared types.
- `combine`'s parameters `a, b: Quantity in Quantity::Additive` carry
  the domain into the `a + b` site.

The machine combines 3 + 4 = 7 under proof, reads it back, and accepts.
Compile-checked only (no system dependency):

```sh
mbx run -p omega -- --check samples/cli/probes/additive_domain_requires/main.omg
mbx run -p omega -- packages update --project samples/cli/probes/additive_domain_requires
```

Both green on Linux x86-64; `omega.lock` publishes locally, ignored.
