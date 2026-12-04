# named proposition roster

Compile-scope probe. No standard-library dependency.

- match_param_moves: `match selected { true -> left, false -> right
  }` moves owned params; literal-arm match on u64 with
  `_ -> fallback` local.
- operand_destination_mix: anonymous comptime arithmetic folds at
  every destination — `(2^64 / 2^64) | 8`, match-arm fractions
  `7/2*2 == 7`, `as u64` on match results. 2^64 literals are
  legal (unbounded comptime).
- named_proposition_roster: three readiness witnesses as constrained
  records (`data FirstReady requires level >= 1 ...`) taken and
  returned by a boundary trait requirement and its conformer.

Compile-checked only (no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/cli/probes/named_proposition_roster/main.omg
mbx run -p omega -- packages update --project samples/cli/probes/named_proposition_roster
```

The probe used to name three `proposition ... evidence Evidence` premises and
outputs in the trait's contract. The owner retired those forms
([mathematical bindings](../../../../wiki/spec/proofs/mathematical_bindings.md#scope)),
so each witness is now an ordinary record whose data `requires` states its fact.
