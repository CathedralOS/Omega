# proposition surface

Compile-scope probe. No standard-library dependency.

- proposition_surface: user predicates — parameterized mathematical
  definitions, alias forwarding, predicate instances in
  requires/ensures, typed literal args, `127u64 as u8` literal
  narrowing.
- trait_operator_crown: `trait Ranked<T> { machine < before }`
  crowned token, generic evidence binder `Order satisfies`,
  `Ascending::before` named call, concrete `machine <` crown.
- mutable_loan_return: `-> @mutable Room` transition-selected loan
  return; sibling fields read before the loan forms; writes
  through the returned borrow.

Compile-checked only (no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/cli/probes/proposition_surface/main.omg
mbx run -p omega -- packages update --project samples/cli/probes/proposition_surface
```

Both green on Linux x86-64; `omega.lock` publishes locally, ignored.

The probe used to declare `proposition` forms with generic, const and machine
binders. The owner retired formula-less and `evidence`-carrying propositions
([mathematical bindings](../../../../wiki/spec/proofs/mathematical_bindings.md#scope)),
so it now names its predicates with `let`. The checker does not yet read a `let`
with generic or const parameters inside a contract.
