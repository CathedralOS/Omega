# named proposition roster

Compile-scope probe. No standard-library dependency.

- match_param_moves: `match selected { true -> left, false -> right
  }` moves owned params; literal-arm match on u64 with
  `_ -> fallback` local.
- operand_destination_mix: anonymous comptime arithmetic folds at
  every destination — `(2^64 / 2^64) | 8`, match-arm fractions
  `7/2*2 == 7`, `as u64` on match results. 2^64 literals are
  legal (unbounded comptime).
- named_proposition_roster: `proposition first_ready() evidence
  Evidence` (evidence = a TRAIT), named `requires first:
  first_ready()`/`ensures first_out: ...` rosters, satisfies impl
  wiring `first_out = local_first`.

Compile-checked only (no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/cli/probes/named_proposition_roster/main.omg
mbx run -p omega -- packages update --project samples/cli/probes/named_proposition_roster
```

The checker refuses this probe: it declares `proposition` forms the specification
excludes and names no replacement for. See the open
[owner question](../../../../OWNER_QUESTIONS.md#open-questions) on formula-less and
evidence-carrying propositions.
