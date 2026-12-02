# Cellular automaton

Rule 90 starts with the centre cell alive and renders 32 generations of a
64-cell grid. `expected_stdout.txt` records the complete output, computed from
the independent rule `next[i] = left XOR right` with dead cells outside the grid.
`input.txt` supplies Enter at the final prompt. Run with `mbx xtask sample-gate --filter samples/cli/simulation/cellular_automaton`; both engines must exit zero and produce that output.

This sample exercises `CANONICALIZE-SCALAR-RANGE-CONTRACTS`: the two grids retain
their original per-element bounds, and `gen`, `rp`, `window`, `cell`, `nv`, `x`
and `cv` retain their original scalar bounds as ordinary data predicates.
The recursive `cells_valid` predicate establishes the grid invariant;
`cell_is_bit` carries it to selected reads. Guarded increments and indexed writes
restore the same obligations before nested calls and returns. No value clamp
substitutes for the original bounds.

The render path also carries current byte facts through nested calls: reading the
ASCII palette establishes the glyph fact, and a byte store preserves the current
ASCII line's UTF-8 domain. Replacing the line or using a multibyte palette must
not preserve that proof.

This customer demonstrates these original bounds through the complete checking,
Terminal Psi and native route. It does not close the parent migration or claim
execution on hosts other than the measured host.

## Reduced check for ranked predicate calls

Save the following as `main.omg` and run `mbx run -p omega -- --check main.omg`.
The guard makes subtraction safe and the recursive call strictly decreases
`n`. The predicate returns false for zero and true for positive inputs.

```omega
machine positive(n: u64) -> bool
terminates by n
{
    transition n > 1 { true -> positive(n - 1), false -> (n == 1) }
}
machine use_it(n: u64) -> bool { positive(n) }
machine main() {}
```

The ordinary call passes. Replace just the `use_it` declaration with
`machine use_it(n: u64) requires positive(n) {}`. At commit
`b9f24859fa5`, signature lowering refuses the symbolic recursive operand.
As a control, use `machine use_it() requires positive(1u64) {}` and add
`machine call() { use_it(); }`. That call passes. Changing the literal to
`0u64` gives a failed caller requirement.

The same distinction matters for the grid. Its predicate denotes a property
of the borrowed cells, and each use still owes formation, termination and the
selected cell's bounds. See [collection invariants](../../../../wiki/spec/language/dependent_values.md#collection-invariants)
and [total arithmetic in contracts](../../../../wiki/spec/proofs/contracts.md#total-arithmetic).
